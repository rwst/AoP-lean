/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Seminorms of words in a family of operators

Let `p` be a seminorm on `V` and `Xⱼ`, `j ∈ κ`, finitely many linear maps `V → V`. The seminorm
`p.words X K` is the sum of the `p (Xⱼ₁ ⋯ Xⱼᵣ f)` over the words with `r ≤ K` letters, with
multiplicities. For `p` the norm of `L²(ℝⁿ)` and `Xⱼ` the coordinates and the partial derivatives
these are the usual Sobolev norms with weights.

An operator `T` is bounded for `p.words X (K + 1)` if it is bounded for `p.words X K` and so are the
commutators `Xⱼ T - T Xⱼ`. So bounds for all `K` follow by induction, without products of many
operators. This file has two such inductions.

## Main definitions

* `Seminorm.words p X K`: the seminorm of the words with at most `K` letters.

## Main results

* `Seminorm.words_transport`: an intertwining map that preserves `p` preserves `p.words X K`;
* `Seminorm.exists_words_velocity_le`: operators `Uᵢ`, `W` that are bounded for `p`, and whose
  commutators with the letters are polynomials of `Uᵢ` and `W`, are bounded for every `p.words X K`;
* `Seminorm.words_evolution_le`: if `Xⱼ E = E (Xⱼ + s Sⱼ)` and the `Sⱼ` are bounded, then
  `p.words X K (E f) ≤ C (1 + |s|)ᴷ p.words X K f`, where `C` does not depend on `s` and `E`.
-/

@[expose] public noncomputable section

namespace Seminorm

variable {𝕜 : Type*} [RCLike 𝕜] {V V' : Type*} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup V'] [Module 𝕜 V'] {κ : Type*} [Fintype κ]

/-- The sum of the `p (Xⱼ₁ ⋯ Xⱼᵣ f)` over the words with `r ≤ K` letters, with multiplicities. -/
def words (p : Seminorm 𝕜 V) (X : κ → Module.End 𝕜 V) : ℕ → Seminorm 𝕜 V
  | 0 => p
  | K + 1 => words p X K + ∑ j, (words p X K).comp (X j)

variable {p : Seminorm 𝕜 V} {X : κ → Module.End 𝕜 V}

lemma words_zero : p.words X 0 = p := rfl

lemma words_succ (K : ℕ) (f : V) :
    p.words X (K + 1) f = p.words X K f + ∑ j, p.words X K (X j f) := by
  rw [words, add_apply, sum_apply]
  rfl

lemma words_le_succ (K : ℕ) (f : V) : p.words X K f ≤ p.words X (K + 1) f := by
  rw [words_succ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => apply_nonneg _ _)

lemma sum_words_le_succ (K : ℕ) (f : V) : ∑ j, p.words X K (X j f) ≤ p.words X (K + 1) f := by
  rw [words_succ]
  exact le_add_of_nonneg_left (apply_nonneg _ _)

lemma words_letter_le (K : ℕ) (j : κ) (f : V) : p.words X K (X j f) ≤ p.words X (K + 1) f :=
  (Finset.single_le_sum (f := fun j => p.words X K (X j f)) (fun _ _ => apply_nonneg _ _)
    (Finset.mem_univ j)).trans (sum_words_le_succ K f)

/-- A map that preserves `p`, and turns the letters `Xⱼ` into `Yⱼ` up to factors of modulus `1`,
preserves the seminorms of the words. -/
theorem words_transport {p' : Seminorm 𝕜 V'} {Y : κ → Module.End 𝕜 V'} {T : V →ₗ[𝕜] V'}
    (hp : ∀ f, p' (T f) = p f) {z : κ → 𝕜} (hz : ∀ j, ‖z j‖ = 1)
    (hT : ∀ j f, Y j (T f) = z j • T (X j f)) (K : ℕ) (f : V) :
    p'.words Y K (T f) = p.words X K f := by
  induction K generalizing f with
  | zero => exact hp f
  | succ K ih =>
    rw [words_succ, words_succ, ih]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hT, map_smul_eq_mul, hz, one_mul, ih]

/-- The order of the letters does not matter. -/
lemma words_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) (K : ℕ) (f : V) :
    p.words (fun j => X (e j)) K f = p.words X K f := by
  induction K generalizing f with
  | zero => rfl
  | succ K ih =>
    simp only [words_succ, ih]
    rw [e.sum_comp fun j => p.words X K (X j f)]

/-- **Operators with bounded commutators.** Let the letters be `Qⱼ` and `Pⱼ`, and let `Uᵢ`, `W` be
bounded by `L ≥ 1` for `p`, commute with the `Qⱼ`, and satisfy
`Pⱼ Uᵢ = Uᵢ Pⱼ + z (δᵢⱼ W - Uᵢ Uⱼ W)` and `Pⱼ W = W Pⱼ - z Uⱼ W²` with `|z| ≤ 1`. Then they are
bounded for the seminorm of the words with at most `K` letters. The bound depends only on `K`, `L`
and the number of letters. An example is `Uᵢ = pᵢ / √(p² + μ²)`, `W = 1 / √(p² + μ²)` for the
coordinates `pᵢ` and the partial derivatives. -/
theorem exists_words_velocity_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Seminorm 𝕜 V)
    (K : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ι ⊕ ι → Module.End 𝕜 V) (U : ι → Module.End 𝕜 V) (W : Module.End 𝕜 V)
      (z : 𝕜), ‖z‖ ≤ 1 → (∀ i f, p (U i f) ≤ L * p f) → (∀ f, p (W f) ≤ L * p f) →
      (∀ i j f, X (.inl j) (U i f) = U i (X (.inl j) f)) →
      (∀ j f, X (.inl j) (W f) = W (X (.inl j) f)) →
      (∀ i j f, X (.inr j) (U i f) =
        U i (X (.inr j) f) + z • ((if j = i then W f else 0) - U i (U j (W f)))) →
      (∀ j f, X (.inr j) (W f) = W (X (.inr j) f) - z • U j (W (W f))) →
      (∀ i f, p.words X K (U i f) ≤ C * p.words X K f) ∧
        ∀ f, p.words X K (W f) ≤ C * p.words X K f := by
  induction K with
  | zero => exact ⟨L, hL, fun X U W z _ hU hW _ _ _ _ => ⟨hU, hW⟩⟩
  | succ K ih =>
    obtain ⟨C, hC, h⟩ := ih
    have h0 : 0 ≤ C := zero_le_one.trans hC
    refine ⟨C + Fintype.card ι * (C + C ^ 3), le_add_of_le_of_nonneg hC (by positivity),
      fun X U W z hz hU hW h1 h2 h3 h4 => ?_⟩
    obtain ⟨hU', hW'⟩ := h X U W z hz hU hW h1 h2 h3 h4
    set N := p.words X K with hN
    have hz' : ∀ f, N (z • f) ≤ N f := fun f => by
      rw [map_smul_eq_mul]
      exact mul_le_of_le_one_left (apply_nonneg _ _) hz
    -- the products of three operators
    have hUUW : ∀ i j f, N (U i (U j (W f))) ≤ C ^ 3 * N f := fun i j f =>
      calc _ ≤ C * (C * (C * N f)) := (hU' i _).trans (mul_le_mul_of_nonneg_left
            ((hU' j _).trans (mul_le_mul_of_nonneg_left (hW' f) h0)) h0)
        _ = _ := by ring
    have hUWW : ∀ j f, N (U j (W (W f))) ≤ C ^ 3 * N f := fun j f =>
      calc _ ≤ C * (C * (C * N f)) := (hU' j _).trans (mul_le_mul_of_nonneg_left
            ((hW' _).trans (mul_le_mul_of_nonneg_left (hW' f) h0)) h0)
        _ = _ := by ring
    -- the step for one operator
    have key : ∀ (T : Module.End 𝕜 V), (∀ f, N (T f) ≤ C * N f) →
        (∀ j f, X (.inl j) (T f) = T (X (.inl j) f)) →
        (∀ j f, N (X (.inr j) (T f)) ≤ C * N (X (.inr j) f) + (C + C ^ 3) * N f) →
        ∀ f, p.words X (K + 1) (T f) ≤
          (C + Fintype.card ι * (C + C ^ 3)) * p.words X (K + 1) f := fun T hT hq hr f => by
      have h5 : ∑ j, N (X (.inl j) (T f)) ≤ C * ∑ j, N (X (.inl j) f) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by rw [hq]; exact hT _
      have h6 : ∑ j, N (X (.inr j) (T f)) ≤
          C * ∑ j, N (X (.inr j) f) + Fintype.card ι * ((C + C ^ 3) * N f) := by
        refine (Finset.sum_le_sum fun j _ => hr j f).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      have h7 : N f ≤ p.words X (K + 1) f := words_le_succ K f
      have h8 : 0 ≤ (Fintype.card ι : ℝ) * (C + C ^ 3) := by positivity
      calc _ = N (T f) + (∑ j, N (X (.inl j) (T f)) + ∑ j, N (X (.inr j) (T f))) := by
            rw [words_succ, Fintype.sum_sum_type]
        _ ≤ C * N f + (C * ∑ j, N (X (.inl j) f) + (C * ∑ j, N (X (.inr j) f) +
              Fintype.card ι * ((C + C ^ 3) * N f))) := add_le_add (hT f) (add_le_add h5 h6)
        _ = C * p.words X (K + 1) f + Fintype.card ι * (C + C ^ 3) * N f := by
            rw [words_succ, Fintype.sum_sum_type]
            ring
        _ ≤ C * p.words X (K + 1) f + Fintype.card ι * (C + C ^ 3) * p.words X (K + 1) f :=
            add_le_add_right (mul_le_mul_of_nonneg_left h7 h8) _
        _ = _ := by ring
    refine ⟨fun i => key (U i) (hU' i) (fun j f => h1 i j f) fun j f => ?_,
      key W hW' h2 fun j f => ?_⟩
    · rw [h3]
      refine (map_add_le_add _ _ _).trans (add_le_add (hU' i _) ((hz' _).trans ?_))
      refine (map_sub_le_add _ _ _).trans ?_
      rw [add_mul]
      refine add_le_add ?_ (hUUW i j f)
      split_ifs
      · exact hW' f
      · rw [map_zero]
        exact mul_nonneg h0 (apply_nonneg _ _)
    · rw [h4]
      refine (map_sub_le_add _ _ _).trans (add_le_add (hW' _) ((hz' _).trans ((hUWW j f).trans ?_)))
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0) (apply_nonneg _ _)

/-- **The growth under an evolution.** If `E` does not increase `p`, and `Xⱼ E = E (Xⱼ + s Sⱼ)` with
operators `Sⱼ` that are bounded for the seminorms of the words, then
`p.words X K (E f) ≤ C (1 + |s|)ᴷ p.words X K f`. Here `C` depends on the bounds for the `Sⱼ`, and
not on `s` and `E`. -/
theorem words_evolution_le (B : ℕ → ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Seminorm 𝕜 V) (X S : κ → Module.End 𝕜 V) (E : Module.End 𝕜 V) (s : ℝ),
      (∀ f, p (E f) ≤ p f) → (∀ k j f, p.words X k (S j f) ≤ B k * p.words X k f) →
      (∀ j f, X j (E f) = E (X j f + (s : 𝕜) • S j f)) →
      ∀ f, p.words X K (E f) ≤ C * (1 + |s|) ^ K * p.words X K f := by
  induction K with
  | zero => exact ⟨1, zero_le_one, fun p X S E s hE _ _ f => by
      rw [pow_zero, one_mul, one_mul]
      exact hE f⟩
  | succ K ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * (1 + Fintype.card κ * |B K|), by positivity, fun p X S E s hE hS hX f => ?_⟩
    set N := p.words X K with hN
    have h1 := h p X S E s hE hS hX
    have h2 : ∀ j, N (X j (E f)) ≤ C * (1 + |s|) ^ K * (N (X j f) + |s| * (|B K| * N f)) :=
      fun j => by
        rw [hX]
        refine (h1 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (map_add_le_add _ _ _).trans (add_le_add_right ?_ _)
        rw [map_smul_eq_mul, RCLike.norm_ofReal]
        refine mul_le_mul_of_nonneg_left ((hS K j f).trans ?_) (abs_nonneg s)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)
    have h3 : 0 ≤ ∑ j, N (X j f) := Finset.sum_nonneg fun j _ => apply_nonneg _ _
    have h4 : 0 ≤ N f := apply_nonneg _ _
    have h5 : 0 ≤ |s| := abs_nonneg s
    have h6 : 0 ≤ (Fintype.card κ : ℝ) * |B K| := by positivity
    calc _ = N (E f) + ∑ j, N (X j (E f)) := words_succ K _
      _ ≤ C * (1 + |s|) ^ K * N f +
            ∑ j, C * (1 + |s|) ^ K * (N (X j f) + |s| * (|B K| * N f)) :=
          add_le_add (h1 f) (Finset.sum_le_sum fun j _ => h2 j)
      _ = C * (1 + |s|) ^ K *
            (N f + ∑ j, N (X j f) + |s| * (Fintype.card κ * |B K| * N f)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ C * (1 + |s|) ^ K *
            ((1 + Fintype.card κ * |B K|) * (1 + |s|) * (N f + ∑ j, N (X j f))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg h6 h4, mul_nonneg h6 h3, mul_nonneg h5 h4, mul_nonneg h5 h3,
            mul_nonneg (mul_nonneg h6 h5) h3]
      _ = _ := by
          rw [words_succ, pow_succ]
          ring

end Seminorm
