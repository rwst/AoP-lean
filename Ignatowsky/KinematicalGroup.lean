/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Ignatowsky.SpaceTime
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation

/-!
# The Lorentz and Galilei groups from the relativity principle

Ignatowsky (1910) derived the Lorentz transformation, up to one constant, from the relativity
principle and the isotropy of space, without a postulate about light. This file proves the version
of V. Gorini, *Linear kinematical groups*, Commun. Math. Phys. **21** (1971), 150–163, in space
dimension at least three.

**The hypothesis.** The changes of inertial frames with a common origin form a group `G` of linear
maps of space-time, and two frames at rest relative to each other differ exactly by a rotation of
space. Nothing is assumed about continuity, about the velocity of the inverse transformation
(reciprocity), or about the directions orthogonal to the motion.

**The proof** differs from Gorini's.
1. Let `X` in `G` have a nonzero velocity. If `R` is the half-turn that reverses the velocity of
   `X⁻¹`, then `g = X R X⁻¹` is an involution in `G` with a nonzero velocity. As `g⁻¹ = g`, the
   velocities of `g` and `g⁻¹` agree.
2. An element of `G` takes the space vectors orthogonal to the velocity of its inverse to space
   vectors orthogonal to its own velocity, and multiplies their lengths by one factor. For an
   involution the factor is `1`. Hence `g` preserves `t² - K |x|²` with `K = (h² - 1)/|u|²`, where
   `g e₀ = (h, u)`.
3. The products `m R m`, with rotations `R`, have all time components between `1` and `2h² - 1`,
   where `h` is that of `m`. Repeating this gives all velocities if `K ≥ 0`. If `K < 0`, it gives
   an element that takes the time axis into space, which is impossible.
4. An element of `G` is determined by its velocity up to a rotation. So `G` contains no others.

Another short proof is due to J.-P. Anker and F. Ziegler, *Relativity without light: A new proof of
Ignatowski's theorem*, J. Geom. Phys. (2020), arXiv:2007.09301. It uses the Lie group structure
that every subgroup of a Lie group has, and covers `n ≥ 2` with the reflections of space and time.
With time reversal at rest there are two more cases, `K < 0` and the Carroll group. The proof here
uses linear algebra only.

## Main results

* `proper_kinematical_iff`: Gorini's Theorem 1.
* `kinematical_iff`: Gorini's Theorem 2, with the reflections of space.
-/

@[expose] public section

open Module InnerProductSpace

namespace Ignatowsky

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- A rotation is a linear isometry of determinant one. -/
abbrev IsRotation [FiniteDimensional ℝ E] (R : E ≃ₗᵢ[ℝ] E) : Prop := LinearMap.det R.toLinearMap = 1

/-- The common hypothesis of the two theorems: `G` contains the rotations, and its elements that
preserve the time axis are isometries of space. -/
structure IsKinematical [FiniteDimensional ℝ E] (G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))) : Prop where
  rot_mem : ∀ R : E ≃ₗᵢ[ℝ] E, IsRotation R → rot R ∈ G
  eq_rot : ∀ L ∈ G, (L e₀).2 = 0 → ∃ R : E ≃ₗᵢ[ℝ] E, L = rot R

namespace IsKinematical

variable [FiniteDimensional ℝ E] {G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))}


/-- An element that preserves the time axis fixes it. -/
theorem apply_e₀ (hG : IsKinematical G) {L} (hL : L ∈ G) (h : (L e₀).2 = 0) : L e₀ = e₀ := by
  obtain ⟨R, rfl⟩ := hG.eq_rot L hL h
  simp [e₀]

/-- No transformation takes the time axis into space. -/
theorem time_ne_zero (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {L} (hL : L ∈ G) :
    (L e₀).1 ≠ 0 := by
  intro h
  obtain ⟨R, hR, hRu, -⟩ := exists_rotation_apply_eq_neg (Nat.le_of_succ_le hE) (L e₀).2
  have h1 : (L⁻¹ * rot R * L) e₀ = -e₀ := by
    have : rot R (L e₀) = -(L e₀) := by ext <;> simp [h, hRu]
    simp only [mul_app, this, map_neg, inv_apply]
  have h2 := hG.apply_e₀ (G.mul_mem (G.mul_mem (G.inv_mem hL) (hG.rot_mem R hR)) hL)
    (by rw [h1]; simp [e₀])
  rw [h1] at h2
  have := congrArg Prod.fst h2
  norm_num [e₀] at this

/-- Conjugation by `L` takes the rotations that fix the velocity of `L⁻¹` to isometries of space
that fix the velocity of `L`. -/
theorem conj_rot (hG : IsKinematical G) {L} (hL : L ∈ G) {D : E ≃ₗᵢ[ℝ] E} (hD : IsRotation D)
    (hw : D (L⁻¹ e₀).2 = (L⁻¹ e₀).2) :
    ∃ D' : E ≃ₗᵢ[ℝ] E, D' (L e₀).2 = (L e₀).2 ∧
      ∀ x : E, L (0, D x) = ((L (0, x)).1, D' (L (0, x)).2) := by
  have h1 : (L * rot D * L⁻¹) e₀ = e₀ := by
    have : rot D (L⁻¹ e₀) = L⁻¹ e₀ := Prod.ext rfl hw
    simp only [mul_app, this, apply_inv]
  obtain ⟨D', hD'⟩ := hG.eq_rot _ (G.mul_mem (G.mul_mem hL (hG.rot_mem D hD)) (G.inv_mem hL))
    (by rw [h1]; rfl)
  have h2 : ∀ p, L (rot D p) = rot D' (L p) := by
    intro p
    rw [← hD']
    simp only [mul_app, inv_apply]
  refine ⟨D', ?_, fun x => ?_⟩
  · have := h2 e₀
    rw [show rot D (e₀ : ℝ × E) = e₀ by simp [e₀]] at this
    exact (congrArg Prod.snd this).symm
  · simpa using h2 (0, x)

/-- `L` takes the vectors of space orthogonal to the velocity of `L⁻¹` to vectors of space
orthogonal to the velocity of `L`. -/
theorem apply_orthogonal (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {L} (hL : L ∈ G) {x : E}
    (hx : ⟪(L⁻¹ e₀).2, x⟫ = 0) :
    (L (0, x)).1 = 0 ∧ ⟪(L e₀).2, (L (0, x)).2⟫ = 0 := by
  obtain ⟨D, hD, hDw, hDx⟩ := exists_rotation_apply_eq_of_orthogonal hE hx (y := -x)
    (by rw [inner_neg_right, hx, neg_zero]) (norm_neg x).symm
  obtain ⟨D', hD'u, h⟩ := hG.conj_rot hL hD hDw
  have h1 := h x
  rw [hDx, show ((0 : ℝ), -x) = -(0, x) by simp, map_neg] at h1
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [Prod.fst_neg, Prod.snd_neg] at h2 h3
  refine ⟨by linarith, ?_⟩
  have h4 := D'.inner_map_map (L e₀).2 (L (0, x)).2
  rw [hD'u, ← h3, inner_neg_right] at h4
  linarith

/-- On these vectors, `L` multiplies all lengths by the same factor. -/
theorem norm_apply_eq (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {L} (hL : L ∈ G) {x y : E}
    (hx : ⟪(L⁻¹ e₀).2, x⟫ = 0) (hy : ⟪(L⁻¹ e₀).2, y⟫ = 0) (hxy : ‖x‖ = ‖y‖) :
    ‖(L (0, x)).2‖ = ‖(L (0, y)).2‖ := by
  obtain ⟨D, hD, hDw, hDx⟩ := exists_rotation_apply_eq_of_orthogonal hE hx hy hxy
  obtain ⟨D', -, h⟩ := hG.conj_rot hL hD hDw
  have h1 := h x
  rw [hDx] at h1
  rw [h1, D'.norm_map]

/-- A nontrivial group contains an involution with nonzero velocity. -/
theorem exists_involution (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G)
    (hnt : ∃ L ∈ G, (L e₀).2 ≠ 0) :
    ∃ g ∈ G, (g e₀).2 ≠ 0 ∧ (∀ p, g (g p) = p) ∧
      LinearMap.det (g : (ℝ × E) →ₗ[ℝ] (ℝ × E)) = 1 := by
  obtain ⟨X, hX, hXu⟩ := hnt
  have hw : (X⁻¹ e₀).2 ≠ 0 := by
    intro h
    have h1 := hG.apply_e₀ (G.inv_mem hX) h
    apply hXu
    rw [← h1, apply_inv]; rfl
  obtain ⟨R, hR, hRw, hRR⟩ := exists_rotation_apply_eq_neg (Nat.le_of_succ_le hE) (X⁻¹ e₀).2
  have hg : X * rot R * X⁻¹ ∈ G := G.mul_mem (G.mul_mem hX (hG.rot_mem R hR)) (G.inv_mem hX)
  refine ⟨X * rot R * X⁻¹, hg, fun h => ?_, fun p => ?_, ?_⟩
  · have h1 := hG.apply_e₀ hg h
    have h2 : rot R (X⁻¹ e₀) = X⁻¹ e₀ := by
      have := congrArg (X⁻¹ ·) h1
      simpa only [mul_app, inv_apply] using this
    have h3 : R (X⁻¹ e₀).2 = (X⁻¹ e₀).2 := congrArg Prod.snd h2
    rw [hRw] at h3
    have h4 : (2 : ℝ) • (X⁻¹ e₀).2 = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h3]; exact neg_add_cancel _
    exact hw ((smul_eq_zero.1 h4).resolve_left two_ne_zero)
  · have : ∀ q : ℝ × E, rot R (rot R q) = q := fun q => by ext <;> simp [hRR]
    simp only [mul_app, inv_apply, this, apply_inv]
  · have := LinearMap.det_conj (rot R : (ℝ × E) →ₗ[ℝ] (ℝ × E)) X
    rw [det_rot, hR] at this
    exact this

/-! ### The constant `K` -/

/-- The action of an involution in `G`, in terms of `g e₀` alone, up to an isometry of the
orthogonal complement of the velocity. -/
theorem involution_apply (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {g} (hg : g ∈ G)
    (hgg : ∀ p, g (g p) = p) (t a : ℝ) {y : E} (hy : ⟪(g e₀).2, y⟫ = 0) :
    ∃ y' : E, ⟪(g e₀).2, y'⟫ = 0 ∧ ‖y'‖ = ‖y‖ ∧
      g (t, a • (g e₀).2 + y) =
        (t * (g e₀).1 + a * (1 - (g e₀).1 ^ 2), (t - a * (g e₀).1) • (g e₀).2 + y') := by
  have hinv : g⁻¹ e₀ = g e₀ := by
    have := inv_apply g (g e₀)
    rwa [hgg] at this
  set h := (g e₀).1 with hh
  set u := (g e₀).2 with hu
  have hge : g e₀ = (h, u) := rfl
  have hT : ∀ x : E, ⟪u, x⟫ = 0 → (g (0, x)).1 = 0 ∧ ⟪u, (g (0, x)).2⟫ = 0 := fun x hx =>
    hG.apply_orthogonal hE hg (by rwa [hinv])
  have hN : ‖(g (0, y)).2‖ = ‖y‖ := by
    by_cases hy0 : y = 0
    · subst hy0
      rw [show ((0 : ℝ), (0 : E)) = 0 from rfl, map_zero]; rfl
    set z := (g (0, y)).2 with hz
    have hgy : g (0, y) = (0, z) := Prod.ext (hT y hy).1 rfl
    have hgz : g (0, z) = (0, y) := by rw [← hgy, hgg]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, show ((0 : ℝ), (0 : E)) = 0 from rfl, map_zero] at hgz
      exact hy0 (congrArg Prod.snd hgz).symm
    have hyn := norm_pos_iff.2 hy0
    have hzn := norm_pos_iff.2 hz0
    have h1 := hG.norm_apply_eq hE hg (x := y) (y := (‖y‖ / ‖z‖) • z) (by rwa [hinv])
      (by rw [hinv, inner_smul_right, (hT y hy).2, mul_zero])
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp)
    rw [show ((0 : ℝ), (‖y‖ / ‖z‖) • z) = (‖y‖ / ‖z‖) • ((0 : ℝ), z) by simp, map_smul, hgz,
      ← hz, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have h2 : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
      field_simp at h1
      linarith
    exact (sq_eq_sq₀ hzn.le hyn.le).1 h2
  have hgu : g (0, u) = (1 - h ^ 2, -(h • u)) := by
    have h1 : ((0 : ℝ), u) = g e₀ - h • e₀ := by rw [hge]; simp [e₀]
    rw [h1, map_sub, map_smul, hgg, hge]
    ext <;> simp [e₀]
    ring
  refine ⟨(g (0, y)).2, (hT y hy).2, hN, ?_⟩
  have h1 : (t, a • u + y) = t • (e₀ : ℝ × E) + a • ((0 : ℝ), u) + (0, y) := by simp [e₀]
  rw [h1, map_add, map_add, map_smul, map_smul, hgu, hge]
  ext
  · simp [(hT y hy).1]
  · simp only [Prod.snd_add, Prod.smul_snd]
    module

variable {K : ℝ}

/-- An involution in `G` preserves `t² - K |x|²` for `K = (h² - 1)/|u|²`, where `g e₀ = (h, u)`. -/
theorem involution_pres (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {g} (hg : g ∈ G)
    (hgg : ∀ p, g (g p) = p) (hu : (g e₀).2 ≠ 0) :
    Pres (((g e₀).1 ^ 2 - 1) / ‖(g e₀).2‖ ^ 2) g ∧
      ((g e₀).1 ^ 2 = 1 → (∀ p, (g p).1 = p.1 * (g e₀).1) ∧ ∀ x : E, ‖(g (0, x)).2‖ = ‖x‖) := by
  have hn : ‖(g e₀).2‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have key : ∀ p : ℝ × E, ∃ (a : ℝ) (y : E), ⟪(g e₀).2, y⟫ = 0 ∧ p = (p.1, a • (g e₀).2 + y) := by
    intro p
    refine ⟨⟪(g e₀).2, p.2⟫ / ‖(g e₀).2‖ ^ 2,
      p.2 - (⟪(g e₀).2, p.2⟫ / ‖(g e₀).2‖ ^ 2) • (g e₀).2, ?_, by simp⟩
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hnorm : ∀ (a : ℝ) (y : E), ⟪(g e₀).2, y⟫ = 0 →
      ‖a • (g e₀).2 + y‖ ^ 2 = a ^ 2 * ‖(g e₀).2‖ ^ 2 + ‖y‖ ^ 2 := by
    intro a y hy
    rw [norm_add_sq_real, inner_smul_left, hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp
  refine ⟨fun p => ?_, fun h1 => ⟨fun p => ?_, fun x => ?_⟩⟩
  · obtain ⟨a, y, hy, hp⟩ := key p
    obtain ⟨y', hy', hyn, hgp⟩ := hG.involution_apply hE hg hgg p.1 a hy
    rw [hp, hgp]
    simp only [hnorm _ _ hy, hnorm _ _ hy', hyn]
    field_simp
    ring
  · obtain ⟨a, y, hy, hp⟩ := key p
    obtain ⟨y', hy', hyn, hgp⟩ := hG.involution_apply hE hg hgg p.1 a hy
    rw [hp, hgp, h1]
    simp
  · obtain ⟨a, y, hy, hp⟩ := key (0, x)
    obtain ⟨y', hy', hyn, hgp⟩ := hG.involution_apply hE hg hgg 0 a hy
    have hx : x = a • (g e₀).2 + y := congrArg Prod.snd hp
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hx, hgp]
    simp only [hnorm _ _ hy, hnorm _ _ hy', hyn]
    linear_combination (a ^ 2 * ‖(g e₀).2‖ ^ 2) * h1

/-! ### All velocities -/

/-- The members of `G` with determinant one that preserve `t² - K |x|²`. -/
def Mem (G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))) (K : ℝ) (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : Prop :=
  L ∈ G ∧ Pres K L ∧ LinearEquiv.det L = 1

theorem det_rot' {R : E ≃ₗᵢ[ℝ] E} (hR : IsRotation R) : LinearEquiv.det (rot R) = 1 := by
  ext
  rw [LinearEquiv.coe_det, det_rot, hR]; rfl

omit [FiniteDimensional ℝ E] in
theorem Mem.mul {L M} (hL : Mem G K L) (hM : Mem G K M) : Mem G K (L * M) :=
  ⟨G.mul_mem hL.1 hM.1, hL.2.1.mul hM.2.1, by rw [map_mul, hL.2.2, hM.2.2, one_mul]⟩

theorem mem_rot (hG : IsKinematical G) {R : E ≃ₗᵢ[ℝ] E} (hR : IsRotation R) : Mem G K (rot R) :=
  ⟨hG.rot_mem R hR, Pres.rot R, det_rot' hR⟩

/-- `m R m` realizes all time components between `1` and `2h² - 1`. -/
theorem exists_time (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) (hK : K ≠ 0) {m} (hm : Mem G K m)
    {k : ℝ} (hk : |(m e₀).1 ^ 2 - k| ≤ |(m e₀).1 ^ 2 - 1|) :
    ∃ m', Mem G K m' ∧ (m' e₀).1 = k := by
  have h1 := hm.2.1.apply_e₀
  have h2 := hm.2.1.inv.apply_e₀
  rw [hm.2.1.inv_fst] at h2
  have h3 : ‖(m e₀).2‖ = ‖(m⁻¹ e₀).2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact mul_left_cancel₀ hK (by linarith)
  have hs : |((m e₀).1 ^ 2 - k) / K| ≤ ‖(m⁻¹ e₀).2‖ ^ 2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hK)]
    refine hk.trans (le_of_eq ?_)
    rw [show (m e₀).1 ^ 2 - 1 = ‖(m⁻¹ e₀).2‖ ^ 2 * K by linarith, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
  obtain ⟨y, hy, hyw⟩ := exists_norm_eq_inner_eq (Nat.le_of_succ_le hE) _ hs
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq (Nat.le_of_succ_le hE) (h3.trans hy.symm)
  refine ⟨m * (rot R * m), hm.mul ((hG.mem_rot hR).mul hm), ?_⟩
  rw [mul_app, hm.2.1.fst_apply, hm.2.1.inv_fst, mul_app, rot_apply]
  simp only [hRy, hyw]
  field_simp
  ring

/-- `K` is not negative: otherwise some `m` in `G` would take the time axis into space. -/
theorem not_neg (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) (hK : K < 0) {g} (hg : Mem G K g)
    (hu : (g e₀).2 ≠ 0) : False := by
  have hu' : 0 < ‖(g e₀).2‖ := norm_pos_iff.2 hu
  have h1 := hg.2.1.apply_e₀
  have hδ : 0 < 1 - (g e₀).1 ^ 2 := by nlinarith [mul_pos (neg_pos.2 hK) (pow_pos hu' 2)]
  have step : ∀ m, Mem G K m → (m e₀).1 ^ 2 < 1 →
      ∃ m', Mem G K m' ∧ 0 < (m' e₀).1 ∧ (m' e₀).1 = 2 * (m e₀).1 ^ 2 - 1 := by
    intro m hm hm1
    have hle : ∀ k, 2 * (m e₀).1 ^ 2 - 1 ≤ k → k ≤ 1 →
        |(m e₀).1 ^ 2 - k| ≤ |(m e₀).1 ^ 2 - 1| := by
      intro k h2 h3
      rw [abs_of_neg (by linarith : (m e₀).1 ^ 2 - 1 < 0), abs_le]
      constructor <;> linarith
    obtain ⟨m', hm', h'⟩ := hG.exists_time hE hK.ne hm (hle _ le_rfl (by linarith))
    refine ⟨m', hm', ?_, h'⟩
    by_contra hneg
    obtain ⟨m₀, hm₀, h0⟩ := hG.exists_time hE hK.ne hm (hle 0 (by linarith) zero_le_one)
    exact hG.time_ne_zero hE hm₀.1 h0
  have it : ∀ n : ℕ, ∃ m, Mem G K m ∧ 0 < (m e₀).1 ∧
      (n + 1) * (1 - (g e₀).1 ^ 2) ≤ 1 - (m e₀).1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨m, hm, h2, h3⟩ := step g hg (by linarith)
      exact ⟨m, hm, h2, by rw [h3]; push_cast; linarith⟩
    | succ n ih =>
      obtain ⟨m, hm, h2, h3⟩ := ih
      have h5 : (1 - (g e₀).1 ^ 2) ≤ (n + 1) * (1 - (g e₀).1 ^ 2) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
      obtain ⟨m', hm', h2', h4⟩ := step m hm (by nlinarith)
      refine ⟨m', hm', h2', ?_⟩
      push_cast
      rw [h4]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (g e₀).1 ^ 2))
  obtain ⟨m, -, h2, h3⟩ := it n
  rw [div_lt_iff₀ hδ] at hn
  linarith

/-- For `K > 0`, every point of the hyperboloid `t² - K |x|² = 1`, `t > 0`, is reached. -/
theorem exists_mem_apply_eq (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) (hK : 0 < K) {g}
    (hg : Mem G K g) (hu : (g e₀).2 ≠ 0) {p : ℝ × E} (hp : p.1 ^ 2 - K * ‖p.2‖ ^ 2 = 1)
    (hp0 : 0 < p.1) : ∃ m, Mem G K m ∧ m e₀ = p := by
  have hu' : 0 < ‖(g e₀).2‖ := norm_pos_iff.2 hu
  have h1 := hg.2.1.apply_e₀
  have hδ : 0 < (g e₀).1 ^ 2 - 1 := by nlinarith [mul_pos hK (pow_pos hu' 2)]
  have step : ∀ m, Mem G K m → 1 < (m e₀).1 ^ 2 → ∀ k, 1 ≤ k → k ≤ 2 * (m e₀).1 ^ 2 - 1 →
      ∃ m', Mem G K m' ∧ (m' e₀).1 = k := by
    intro m hm hm1 k h2 h3
    refine hG.exists_time hE hK.ne' hm ?_
    rw [abs_of_pos (by linarith : 0 < (m e₀).1 ^ 2 - 1), abs_le]
    constructor <;> linarith
  have it : ∀ n : ℕ, ∃ m, Mem G K m ∧ 1 + (n + 1) * ((g e₀).1 ^ 2 - 1) ≤ (m e₀).1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨m, hm, h3⟩ := step g hg (by linarith) _ (by linarith) le_rfl
      exact ⟨m, hm, by rw [h3]; push_cast; linarith⟩
    | succ n ih =>
      obtain ⟨m, hm, h3⟩ := ih
      have h5 : ((g e₀).1 ^ 2 - 1) ≤ (n + 1) * ((g e₀).1 ^ 2 - 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
      obtain ⟨m', hm', h4⟩ := step m hm (by nlinarith) _ (by nlinarith) le_rfl
      refine ⟨m', hm', ?_⟩
      push_cast
      rw [h4]
      nlinarith
  have hp1 : 1 ≤ p.1 := by nlinarith [mul_nonneg hK.le (sq_nonneg ‖p.2‖)]
  obtain ⟨n, hn⟩ := exists_nat_gt (p.1 / ((g e₀).1 ^ 2 - 1))
  rw [div_lt_iff₀ hδ] at hn
  obtain ⟨m, hm, h2⟩ := it n
  have h3 : p.1 + 1 < (m e₀).1 := by linarith
  obtain ⟨m', hm', h4⟩ := step m hm (by nlinarith) p.1 hp1 (by nlinarith)
  have h5 := hm'.2.1.apply_e₀
  rw [h4] at h5
  have h6 : ‖(m' e₀).2‖ = ‖p.2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact mul_left_cancel₀ hK.ne' (by linarith)
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq (Nat.le_of_succ_le hE) h6
  exact ⟨rot R * m', (hG.mem_rot hR).mul hm', by rw [mul_app, rot_apply, h4, hRy]⟩

/-- Two members with the same velocity differ by an isometry of space. -/
theorem eq_mul_rot (hG : IsKinematical G) {L m} (hL : L ∈ G) (hm : m ∈ G) {s : ℝ}
    (h : L e₀ = s • m e₀) : s = 1 ∧ ∃ R : E ≃ₗᵢ[ℝ] E, L = m * rot R := by
  have h1 : (m⁻¹ * L) e₀ = s • e₀ := by rw [mul_app, h, map_smul, inv_apply]
  have hmem := G.mul_mem (G.inv_mem hm) hL
  have h2 : ((m⁻¹ * L) e₀).2 = 0 := by rw [h1]; simp [e₀]
  obtain ⟨R, hR⟩ := hG.eq_rot _ hmem h2
  refine ⟨?_, R, by rw [← hR, mul_inv_cancel_left]⟩
  have h3 := hG.apply_e₀ hmem h2
  rw [h1] at h3
  simpa [e₀] using congrArg Prod.fst h3

/-- For `K > 0`, all elements of `G` are orthochronous Lorentz transformations. The velocity of
`L` cannot be faster than light or equal to it, because `G` already contains too much. -/
theorem lorentz_of_mem (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) (hK : 0 < K) {g}
    (hg : Mem G K g) (hu : (g e₀).2 ≠ 0) {L} (hL : L ∈ G) : Pres K L ∧ 0 < (L e₀).1 := by
  have hreach := fun {p} => hG.exists_mem_apply_eq hE hK hg hu (p := p)
  have ht := hG.time_ne_zero hE hL
  rcases lt_trichotomy ((L e₀).1 ^ 2 - K * ‖(L e₀).2‖ ^ 2) 0 with hq | hq | hq
  · -- spacelike: some member of `G` takes it into space
    exfalso
    obtain ⟨t, ht'⟩ : ∃ t, t = (L e₀).1 := ⟨_, rfl⟩
    obtain ⟨v, hv'⟩ : ∃ v, v = (L e₀).2 := ⟨_, rfl⟩
    rw [← ht', ← hv'] at hq
    have hv : 0 < K * ‖v‖ ^ 2 := by nlinarith [sq_nonneg t]
    obtain ⟨N, hN⟩ : ∃ N, N = K * ‖v‖ ^ 2 := ⟨_, rfl⟩
    rw [← hN] at hq hv
    have hd : 0 < N ^ 2 - N * t ^ 2 := by nlinarith
    set r := √(N ^ 2 - N * t ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hd
    have hr2 : r ^ 2 = N ^ 2 - N * t ^ 2 := Real.sq_sqrt hd.le
    obtain ⟨m, hm, hme⟩ := hreach (p := (N / r, (t / r) • v)) (by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      rw [show K * (t ^ 2 / r ^ 2 * ‖v‖ ^ 2) = t ^ 2 / r ^ 2 * N by rw [hN]; ring,
        show N ^ 2 / r ^ 2 - t ^ 2 / r ^ 2 * N = (N ^ 2 - N * t ^ 2) / r ^ 2 by ring, ← hr2]
      exact div_self (by positivity)) (by positivity)
    refine hG.time_ne_zero hE (G.mul_mem (G.inv_mem hm.1) hL) ?_
    rw [mul_app, hm.2.1.inv.fst_apply, inv_inv, hme, ← ht', ← hv']
    simp only [inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hN]
    ring
  · -- lightlike: some member of `G` rescales it
    exfalso
    obtain ⟨z, hz, hvz, -⟩ := exists_ne_zero_orthogonal hE (L e₀).2 (L e₀).2
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h3K : (√(3 / K)) ^ 2 = 3 / K := Real.sq_sqrt (by positivity)
    obtain ⟨m, hm, hme⟩ := hreach (p := (2, (√(3 / K) / ‖z‖) • z)) (by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, h3K]
      field_simp; norm_num) (by norm_num)
    have h1 : (m⁻¹ (L e₀)).1 = 2 * (L e₀).1 := by
      rw [hm.2.1.inv.fst_apply, inv_inv, hme]
      simp only [inner_smul_right, hvz]
      ring
    have h2 := hm.2.1.inv (L e₀)
    rw [hq, h1] at h2
    have h3 : ‖(m⁻¹ (L e₀)).2‖ = ‖(2 : ℝ) • (L e₀).2‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul, mul_pow]
      apply mul_left_cancel₀ hK.ne'
      rw [Real.norm_eq_abs, sq_abs]
      linear_combination -h2 + 4 * hq
    obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq (Nat.le_of_succ_le hE) h3
    have h4 := (hG.eq_mul_rot (L := rot R * (m⁻¹ * L)) (m := L) (s := 2)
      (G.mul_mem (hG.rot_mem R hR) (G.mul_mem (G.inv_mem hm.1) hL)) hL (by
        rw [mul_app, mul_app, rot_apply, h1, hRy]; rfl)).1
    norm_num at h4
  · -- timelike
    set q := (L e₀).1 ^ 2 - K * ‖(L e₀).2‖ ^ 2
    set s := SignType.sign (L e₀).1 * √q with hs
    have hq2 : √q ^ 2 = q := Real.sq_sqrt hq.le
    have hqs : 0 < √q := Real.sqrt_pos.2 hq
    have hs2 : s ^ 2 = q := by
      rcases lt_or_gt_of_ne ht with h | h <;> simp [hs, h, hq2]
    have hsp : 0 < s⁻¹ * (L e₀).1 := by
      rcases lt_or_gt_of_ne ht with h | h
      · have : s < 0 := by simp [hs, h, hq]
        exact mul_pos_of_neg_of_neg (inv_lt_zero.2 this) h
      · have : 0 < s := by simp [hs, h, hq]
        positivity
    have hs0 : s ≠ 0 := by rintro h; rw [h] at hsp; simp at hsp
    obtain ⟨m, hm, hme⟩ := hreach (p := s⁻¹ • L e₀) (by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs, mul_pow,
        sq_abs, inv_pow, hs2]
      rw [show q⁻¹ * (L e₀).1 ^ 2 - K * (q⁻¹ * ‖(L e₀).2‖ ^ 2) = q⁻¹ * q by ring]
      exact inv_mul_cancel₀ hq.ne') hsp
    obtain ⟨h1, R, hR⟩ := hG.eq_mul_rot hL hm.1 (s := s) (by rw [hme, smul_inv_smul₀ hs0])
    rw [h1, inv_one, one_mul] at hsp
    exact ⟨by rw [hR]; exact hm.2.1.mul (Pres.rot R), hsp⟩

/-- For `K > 0`, every orthochronous Lorentz transformation is an element of `G` times an isometry
of space. -/
theorem lorentz_eq_mul (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) (hK : 0 < K) {g}
    (hg : Mem G K g) (hu : (g e₀).2 ≠ 0) {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} (hL : Pres K L)
    (h0 : 0 < (L e₀).1) : ∃ m ∈ G, LinearEquiv.det m = 1 ∧ ∃ R : E ≃ₗᵢ[ℝ] E, L = m * rot R := by
  obtain ⟨m, hm, hme⟩ := hG.exists_mem_apply_eq hE hK hg hu hL.apply_e₀ h0
  obtain ⟨R, hR⟩ := (hm.2.1.inv.mul hL).exists_eq_rot hK.ne' (by rw [mul_app, ← hme, inv_apply])
  exact ⟨m, hm.1, hm.2.2, R, by rw [← hR, mul_inv_cancel_left]⟩

/-! ### The Galilean case -/

/-- The Galilei transformations of determinant one in `G`. -/
def MemGal (G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))) (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : Prop :=
  L ∈ G ∧ IsGal L ∧ LinearEquiv.det L = 1

omit [FiniteDimensional ℝ E] in
theorem MemGal.mul {L M} (hL : MemGal G L) (hM : MemGal G M) : MemGal G (L * M) :=
  ⟨G.mul_mem hL.1 hM.1, hL.2.1.mul hM.2.1, by rw [map_mul, hL.2.2, hM.2.2, one_mul]⟩

theorem memGal_rot (hG : IsKinematical G) {R : E ≃ₗᵢ[ℝ] E} (hR : IsRotation R) :
    MemGal G (rot R) := ⟨hG.rot_mem R hR, IsGal.rot R, det_rot' hR⟩

/-- For `K = 0`, every velocity is reached. -/
theorem exists_memGal_apply_eq (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {g}
    (hg : MemGal G g) (hu : (g e₀).2 ≠ 0) (v : E) : ∃ m, MemGal G m ∧ m e₀ = (1, v) := by
  have step : ∀ m, MemGal G m → ∀ v : E, ‖v‖ ≤ 2 * ‖(m e₀).2‖ → ∃ m', MemGal G m' ∧
      m' e₀ = (1, v) := by
    intro m hm v hv
    have hme : m e₀ = (1, (m e₀).2) := Prod.ext (hm.2.1.1 _) rfl
    set u := (m e₀).2
    obtain ⟨y, hy, hyu⟩ := exists_norm_eq_inner_eq (Nat.le_of_succ_le hE) u
      (s := ‖v‖ ^ 2 / 2 - ‖u‖ ^ 2) (by
        rw [abs_le]; constructor <;> nlinarith [norm_nonneg v, norm_nonneg u])
    have hz := hm.2.1.inv.2 y
    have hz' := hm.2.1.inv.apply_zero y
    obtain ⟨R, hR, hRu⟩ := exists_rotation_apply_eq (Nat.le_of_succ_le hE) (hy.symm.trans hz.symm)
    have h1 : (m * (rot R * m)) e₀ = (1, u + y) := by
      rw [mul_app, mul_app, hme, rot_apply]
      simp only [hRu]
      rw [show ((1 : ℝ), (m⁻¹ (0, y)).2) = e₀ + (0, (m⁻¹ (0, y)).2) by simp [e₀], ← hz', map_add,
        apply_inv, hme]
      simp
    have h2 : ‖u + y‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_comm, hyu, hy]
      ring
    obtain ⟨R', hR', hRv⟩ := exists_rotation_apply_eq (Nat.le_of_succ_le hE) h2
    exact ⟨rot R' * (m * (rot R * m)), (hG.memGal_rot hR').mul (hm.mul ((hG.memGal_rot hR).mul hm)),
      by rw [mul_app, h1, rot_apply, hRv]⟩
  have hu' : 0 < ‖(g e₀).2‖ := norm_pos_iff.2 hu
  have it : ∀ n : ℕ, ∃ m, MemGal G m ∧ (n + 1) * ‖(g e₀).2‖ ≤ ‖(m e₀).2‖ := by
    intro n
    induction n with
    | zero => exact ⟨g, hg, by simp⟩
    | succ n ih =>
      obtain ⟨m, hm, h1⟩ := ih
      obtain ⟨m', hm', h2⟩ := step m hm ((2 : ℝ) • (m e₀).2) (by rw [norm_smul]; norm_num)
      refine ⟨m', hm', ?_⟩
      rw [h2, norm_smul]
      push_cast
      norm_num
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu'.le]
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / ‖(g e₀).2‖)
  rw [div_lt_iff₀ hu'] at hn
  obtain ⟨m, hm, h1⟩ := it n
  exact step m hm v (by nlinarith)

/-- For `K = 0`, all elements of `G` are Galilei transformations. -/
theorem gal_of_mem (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {g}
    (hg : MemGal G g) (hu : (g e₀).2 ≠ 0) {L} (hL : L ∈ G) : IsGal L := by
  have ht := hG.time_ne_zero hE hL
  obtain ⟨m, hm, hme⟩ := hG.exists_memGal_apply_eq hE hg hu ((L e₀).1⁻¹ • (L e₀).2)
  obtain ⟨-, R, hR⟩ := hG.eq_mul_rot hL hm.1 (s := (L e₀).1) (by
    rw [hme]; ext <;> simp [ht])
  rw [hR]
  exact hm.2.1.mul (IsGal.rot R)

/-- For `K = 0`, every Galilei transformation is an element of `G` times an isometry of space. -/
theorem gal_eq_mul (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) {g}
    (hg : MemGal G g) (hu : (g e₀).2 ≠ 0) {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} (hL : IsGal L) :
    ∃ m ∈ G, LinearEquiv.det m = 1 ∧ ∃ R : E ≃ₗᵢ[ℝ] E, L = m * rot R := by
  obtain ⟨m, hm, hme⟩ := hG.exists_memGal_apply_eq hE hg hu (L e₀).2
  have h0 : L e₀ = (1, (L e₀).2) := Prod.ext (hL.1 _) rfl
  have h1 := hm.2.1.inv.mul hL
  obtain ⟨R, hR⟩ := exists_eq_rot (L := m⁻¹ * L) (by rw [mul_app, h0, ← hme, inv_apply])
    (fun x => h1.1 _) h1.2
  exact ⟨m, hm.1, hm.2.2, R, by rw [← hR, mul_inv_cancel_left]⟩

/-- The classification, for both theorems: `G` lies in one of the groups, and exhausts it up to
isometries of space. -/
theorem classification (hE : 3 ≤ finrank ℝ E) (hG : IsKinematical G) :
    G ≤ restGroup E ∨ ∃ H, (H = galileiGroup E ∨ ∃ c > 0, H = lorentzGroup E c) ∧ G ≤ H ∧
      ∀ L ∈ H, ∃ m ∈ G, LinearEquiv.det m = 1 ∧ ∃ R : E ≃ₗᵢ[ℝ] E, L = m * rot R := by
  by_cases hnt : ∃ L ∈ G, (L e₀).2 ≠ 0
  swap
  · push Not at hnt
    exact Or.inl fun L hL => hG.eq_rot L hL (hnt L hL)
  right
  obtain ⟨g, hg, hu, hgg, hdet⟩ := hG.exists_involution hE hnt
  have hdet' : LinearEquiv.det g = 1 := by ext; rw [LinearEquiv.coe_det, hdet]; rfl
  obtain ⟨h1, h2⟩ := hG.involution_pres hE hg hgg hu
  have hu' : 0 < ‖(g e₀).2‖ := norm_pos_iff.2 hu
  set K := ((g e₀).1 ^ 2 - 1) / ‖(g e₀).2‖ ^ 2 with hKdef
  rcases lt_trichotomy K 0 with hK | hK | hK
  · exact (hG.not_neg hE hK ⟨hg, h1, hdet'⟩ hu).elim
  · refine ⟨galileiGroup E, Or.inl rfl, ?_⟩
    have hh : (g e₀).1 ^ 2 = 1 := by
      have := (div_eq_zero_iff.1 (hKdef.symm.trans hK)).resolve_right (by positivity)
      linarith
    obtain ⟨h3, h4⟩ := h2 hh
    obtain ⟨m, hm, hmu⟩ : ∃ m, MemGal G m ∧ (m e₀).2 ≠ 0 := by
      rcases sq_eq_one_iff.1 hh with h | h
      · exact ⟨g, ⟨hg, ⟨fun p => by rw [h3, h, mul_one], h4⟩, hdet'⟩, hu⟩
      · -- time is reversed: conjugate a half-turn once more
        obtain ⟨R, hR, hRu, -⟩ := exists_rotation_apply_eq_neg (Nat.le_of_succ_le hE) (g e₀).2
        have hgal : IsGal (g * (rot R * g)) := by
          refine ⟨fun p => ?_, fun x => ?_⟩
          · rw [mul_app, mul_app, h3, rot_apply, h3 p, h]; ring
          · have h5 : g (0, x) = (0, (g (0, x)).2) := Prod.ext (by rw [h3, zero_mul]) rfl
            rw [mul_app, mul_app, h5, rot_apply, h4, R.norm_map, h4]
        refine ⟨g * (rot R * g), ⟨G.mul_mem hg (G.mul_mem (hG.rot_mem R hR) hg), hgal, by
          rw [map_mul, map_mul, hdet', det_rot' hR, one_mul, one_mul]⟩, ?_⟩
        have h6 : rot R (g e₀) = -(2 : ℝ) • e₀ - g e₀ := by
          rw [rot_apply, hRu]
          refine Prod.ext ?_ ?_
          · change (g e₀).1 = -(2 : ℝ) * 1 - (g e₀).1
            rw [h]; norm_num
          · change -(g e₀).2 = -(2 : ℝ) • (0 : E) - (g e₀).2
            simp
        have h7 : (g * (rot R * g)) e₀ = -(2 : ℝ) • g e₀ - e₀ := by
          rw [mul_app, mul_app, h6, map_sub, map_smul, hgg]
        rw [h7]
        simpa [e₀] using hu
    exact ⟨fun L hL => hG.gal_of_mem hE hm hmu hL, fun L hL => hG.gal_eq_mul hE hm hmu hL⟩
  · have hc : 1 / (1 / √K) ^ 2 = K := by rw [div_pow, Real.sq_sqrt hK.le]; field_simp
    refine ⟨lorentzGroup E (1 / √K), Or.inr ⟨_, by positivity, rfl⟩, fun L hL => ?_,
      fun L hL => ?_⟩
    · rw [mem_lorentzGroup, hc]
      exact hG.lorentz_of_mem hE hK ⟨hg, h1, hdet'⟩ hu hL
    · rw [mem_lorentzGroup, hc] at hL
      exact hG.lorentz_eq_mul hE hK ⟨hg, h1, hdet'⟩ hu hL.1 hL.2

end IsKinematical

/-! ## The theorems -/

section Theorems

variable [FiniteDimensional ℝ E]

theorem rot_mem_detOne {R : E ≃ₗᵢ[ℝ] E} : rot R ∈ detOne E ↔ IsRotation R := by
  rw [mem_detOne, ← Units.val_inj, LinearEquiv.coe_det, det_rot, Units.val_one]

omit [FiniteDimensional ℝ E] in
theorem rot_mem_galileiGroup (R : E ≃ₗᵢ[ℝ] E) : rot R ∈ galileiGroup E := IsGal.rot R

omit [FiniteDimensional ℝ E] in
theorem rot_mem_lorentzGroup (R : E ≃ₗᵢ[ℝ] E) (c : ℝ) : rot R ∈ lorentzGroup E c :=
  ⟨Pres.rot R, by simp [e₀]⟩

/-- In each of the three groups, the elements that preserve the time axis are the isometries of
space. -/
theorem rest_iff {H : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))}
    (hH : H = restGroup E ∨ H = galileiGroup E ∨ ∃ c > 0, H = lorentzGroup E c)
    (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : L ∈ H ∧ (L e₀).2 = 0 ↔ L ∈ restGroup E := by
  constructor
  · rintro ⟨hL, h0⟩
    rcases hH with rfl | rfl | ⟨c, hc, rfl⟩
    · exact hL
    · exact exists_eq_rot (Prod.ext (hL.1 _) h0) (fun x => hL.1 _) hL.2
    · have h1 := hL.1.apply_e₀
      rw [h0] at h1
      have h2 : (L e₀).1 = 1 := by
        have := hL.2
        simp only [norm_zero] at h1
        nlinarith
      exact hL.1.exists_eq_rot (by positivity) (Prod.ext h2 h0)
  · rintro ⟨R, rfl⟩
    refine ⟨?_, by simp [e₀]⟩
    rcases hH with rfl | rfl | ⟨c, hc, rfl⟩
    exacts [⟨R, rfl⟩, rot_mem_galileiGroup R, rot_mem_lorentzGroup R c]

/-- **Gorini's theorem** (Theorem 1). Let `G` be a group of linear transformations of space-time,
with space of dimension at least three. The elements of `G` that preserve the time axis are exactly
the rotations of space if and only if `G` is the group of rotations, the proper Galilei group, or
the proper orthochronous Lorentz group for some invariant speed `c > 0`. -/
theorem proper_kinematical_iff (hE : 3 ≤ finrank ℝ E) (G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))) :
    (∀ L, L ∈ G ∧ (L e₀).2 = 0 ↔ L ∈ restGroup E ⊓ detOne E) ↔
      G = restGroup E ⊓ detOne E ∨ G = galileiGroup E ⊓ detOne E ∨
        ∃ c > 0, G = lorentzGroup E c ⊓ detOne E := by
  constructor
  · intro h
    have hG : IsKinematical G :=
      ⟨fun R hR => ((h _).2 ⟨⟨R, rfl⟩, rot_mem_detOne.2 hR⟩).1, fun L hL h0 => ((h L).1 ⟨hL, h0⟩).1⟩
    have hrest : ∀ L ∈ G, L ∈ restGroup E → L ∈ detOne E := fun L hL ⟨R, hR⟩ =>
      ((h L).1 ⟨hL, by rw [hR]; simp [e₀]⟩).2
    rcases hG.classification hE with h1 | ⟨H, hH, h1, h2⟩
    · exact Or.inl (le_antisymm (fun L hL => ⟨h1 hL, hrest L hL (h1 hL)⟩)
        fun L hL => ((h L).2 hL).1)
    · have hGH : G = H ⊓ detOne E := by
        have h4 : G ≤ detOne E := fun L hL => by
          obtain ⟨m, hm, hd, R, hR⟩ := h2 L (h1 hL)
          have h3 : rot R ∈ G := by
            rw [show rot R = m⁻¹ * L by rw [hR, inv_mul_cancel_left]]
            exact G.mul_mem (G.inv_mem hm) hL
          rw [hR]
          exact (detOne E).mul_mem hd (hrest _ h3 ⟨R, rfl⟩)
        refine le_antisymm (le_inf h1 h4) fun L hL => ?_
        obtain ⟨m, hm, hd, R, hR⟩ := h2 L hL.1
        have h3 : rot R ∈ detOne E := by
          rw [show rot R = m⁻¹ * L by rw [hR, inv_mul_cancel_left]]
          exact (detOne E).mul_mem ((detOne E).inv_mem hd) hL.2
        rw [hR]
        exact G.mul_mem hm (hG.rot_mem R (rot_mem_detOne.1 h3))
      rcases hH with rfl | ⟨c, hc, rfl⟩
      exacts [Or.inr (Or.inl hGH), Or.inr (Or.inr ⟨c, hc, hGH⟩)]
  · intro h L
    obtain ⟨H, hH, rfl⟩ : ∃ H, (H = restGroup E ∨ H = galileiGroup E ∨
        ∃ c > 0, H = lorentzGroup E c) ∧ G = H ⊓ detOne E := by
      rcases h with h | h | ⟨c, hc, h⟩
      exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr (Or.inl rfl), h⟩, ⟨_, Or.inr (Or.inr ⟨c, hc, rfl⟩), h⟩]
    rw [Subgroup.mem_inf, Subgroup.mem_inf, ← rest_iff hH L]
    tauto

/-- **Gorini's theorem with reflections** (Theorem 2). The elements of `G` that preserve the time
axis are exactly the isometries of space if and only if `G` is the group of isometries of space, the
Galilei group, or the orthochronous Lorentz group for some invariant speed `c > 0`. -/
theorem kinematical_iff (hE : 3 ≤ finrank ℝ E) (G : Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E))) :
    (∀ L, L ∈ G ∧ (L e₀).2 = 0 ↔ L ∈ restGroup E) ↔
      G = restGroup E ∨ G = galileiGroup E ∨ ∃ c > 0, G = lorentzGroup E c := by
  refine ⟨fun h => ?_, rest_iff⟩
  have hrot : ∀ R : E ≃ₗᵢ[ℝ] E, rot R ∈ G := fun R => ((h _).2 ⟨R, rfl⟩).1
  have hG : IsKinematical G := ⟨fun R _ => hrot R, fun L hL h0 => (h L).1 ⟨hL, h0⟩⟩
  rcases hG.classification hE with h1 | ⟨H, hH, h1, h2⟩
  · exact Or.inl (le_antisymm h1 fun L hL => ((h L).2 hL).1)
  · have hGH : G = H := by
      refine le_antisymm h1 fun L hL => ?_
      obtain ⟨m, hm, -, R, hR⟩ := h2 L hL
      rw [hR]
      exact G.mul_mem hm (hrot R)
    rcases hH with rfl | ⟨c, hc, rfl⟩
    exacts [Or.inr (Or.inl hGH), Or.inr (Or.inr ⟨c, hc, hGH⟩)]

end Theorems

end Ignatowsky
