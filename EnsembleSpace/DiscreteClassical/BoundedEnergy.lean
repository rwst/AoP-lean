/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.EntropyDiscontinuity
public import EnsembleSpace.DiscreteClassical.FiniteMean
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# At bounded energy the entropy is continuous for the mixing distance

The paragraph "At bounded energy the two topologies agree" after Theorem 18 of the note on ensemble
space completeness (`book-problems/ES4/ES4.tex`), for the discrete classical spaces.

Let the outcome `i` have the energy `Nᵢ ≥ 0`, and let the partition function `Z(β) = ∑ᵢ e^(-β Nᵢ)`
be finite for every `β > 0`, that is, at every temperature. Then on the distributions of mean energy
at most `h` the limits for `D` are also limits in `τ_S`. The example of Theorem 18 (c), where a
vanishing probability carries one bit of entropy, needs an unbounded energy.

The proof is shorter than the one of the note, which cuts the surprisal off. The terms of the series

`β ⟨N⟩ + e⁻¹ Z(β) - S = ∑ᵢ (β Nᵢ aᵢ + e^(-1 - β Nᵢ) - aᵢ log (1/aᵢ))`

are not negative and continuous in the probabilities. So `S` is lower semicontinuous for `D`, and so
is `β ⟨N⟩ - S`, which is `β` times the free energy. If `D(uₙ, a) → 0`, the entropy of `uₙ` exceeds
the one of `a` in the limit by at most `β (⟨N⟩(uₙ) - ⟨N⟩(a)) ≤ β h`, for every `β > 0`. If the mean
energies converge to the one of `a`, this bound is zero in the limit, and one `β` suffices.

The condition on the temperatures is also necessary. If `Z(β)` is infinite, there are infinitely
many `n` with more than `e^(β n / 2)` outcomes of energy at most `n`. Replace a fixed outcome with
the probability `1/(n+1)` by one of them, each equally likely. The mean energy stays bounded, the
mixing distance tends to zero, and the entropy stays above a positive number.

The example of the note has `2ʲ` states of the energy `j ε` for every `j`. Its partition function is
finite only for `β ε > log 2`. The distributions that replace the ground state with the probability
`1/n` by one of the `2ⁿ` states of the energy `n ε` all have the mean energy `ε`. They tend to the
ground state for `D`, but their entropies tend to one bit.

All results except the example hold for the weighted entropies of
`EnsembleSpace.DiscreteClassical.Basic`, the necessity for weights bounded below by a positive
number. The distributions of finite mean energy are those of
`EnsembleSpace.DiscreteClassical.FiniteMean`.

## Main definitions

* `EnsembleSpace.DiscreteClassical.DoublingLevels`: the states of the example, with their energy;
* `EnsembleSpace.DiscreteClassical.DoublingLevels.heat`: the sequence of the example.

## Main results

* `EnsembleSpace.DiscreteClassical.FiniteMean.weightedEntropy_le`: `S ≤ β ⟨N⟩ + e⁻¹ Z(β)`;
* `EnsembleSpace.DiscreteClassical.FiniteMean.tendsto_of_mean_le`: at bounded energy `D → 0` implies
  convergence in `τ_S`;
* `EnsembleSpace.DiscreteClassical.FiniteMean.tendsto_of_tendsto_mean`: if the mean energies
  converge, `Z(β) < ∞` for one `β` is enough;
* `EnsembleSpace.DiscreteClassical.FiniteMean.forall_summable_exp_iff`: at bounded energy, a finite
  partition function at every temperature is necessary and sufficient;
* `EnsembleSpace.DiscreteClassical.DoublingLevels.summable_exp_iff`,
  `EnsembleSpace.DiscreteClassical.DoublingLevels.mean_heat`,
  `EnsembleSpace.DiscreteClassical.DoublingLevels.tendsto_weightedEntropy_heat`,
  `EnsembleSpace.DiscreteClassical.DoublingLevels.not_tendsto_heat`: the example.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval
open scoped NNReal

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1} {N : α → ℝ≥0} {ι : Type*} {l : Filter ι}

/-! ### Semicontinuity -/

/-- If `D(uₙ, a) → 0`, the probability of every outcome converges. -/
lemma tendsto_apply {u : ι → Distribution w} {a : Distribution w}
    (hD : Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0)) (i : α) :
    Tendsto (fun n ↦ u n i) l (𝓝 (a i)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hD)
  rw [mixingDistance_eq_tvDist]
  exact abs_sub_le_tvDist (u n) a i

/-- Fatou's lemma for series, along a filter: a number below the sum of the limits is eventually
below the sums. -/
lemma eventually_lt_of_lt_tsum {f : ι → α → ℝ} {F : ι → ℝ} {g : α → ℝ} {G c : ℝ}
    (hf₀ : ∀ n i, 0 ≤ f n i) (hf : ∀ n, HasSum (f n) (F n)) (hg : HasSum g G)
    (h : ∀ i, Tendsto (fun n ↦ f n i) l (𝓝 (g i))) (hc : c < G) : ∀ᶠ n in l, c < F n := by
  obtain ⟨s, hs⟩ := (hg.eventually (lt_mem_nhds hc)).exists
  filter_upwards [(tendsto_finsetSum s fun i _ ↦ h i).eventually (lt_mem_nhds hs)] with n hn
  exact hn.trans_le (sum_le_hasSum s (fun i _ ↦ hf₀ n i) (hf n))

/-- The entropy is lower semicontinuous for the mixing distance. -/
lemma eventually_lt_weightedEntropy {u : ι → Distribution w} {a : Distribution w}
    (hD : Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0)) {c : ℝ} (hc : c < weightedEntropy a) :
    ∀ᶠ n in l, c < weightedEntropy (u n) :=
  eventually_lt_of_lt_tsum (fun n ↦ entropyTerm_nonneg (u n)) (fun n ↦ hasSum_weightedEntropy (u n))
    (hasSum_weightedEntropy a)
    (fun i ↦ ((continuous_negMulLog.tendsto _).comp (tendsto_apply hD i)).const_mul _) hc

namespace FiniteMean

/-- The limit for `D` of distributions with bounded means has a finite mean. -/
lemma mem_finiteMeans_of_tendsto [l.NeBot] {u : ι → FiniteMean w N} {a : Distribution w} {h : ℝ}
    (hN : ∀ᶠ n in l, mean (u n) ≤ h)
    (hD : Tendsto (fun n ↦ mixingDistance (dist (u n)) a) l (𝓝 0)) : a ∈ finiteMeans w N := by
  refine summable_of_sum_le (c := h) (fun i ↦ mul_nonneg (N i).2 (a.nonneg i)) fun s ↦ ?_
  refine le_of_tendsto (tendsto_finsetSum s fun i _ ↦ (tendsto_apply hD i).const_mul (N i : ℝ)) ?_
  filter_upwards [hN] with n hn
  exact (sum_le_hasSum s (fun i _ ↦ mul_nonneg (N i).2 ((dist (u n)).nonneg i))
    (hasSum_mean (u n))).trans hn

/-! ### The entropy and the mean -/

/-- `w x log (1/x) ≤ β N x + e^(-1 - β N)`. -/
lemma entropyTerm_le (β : ℝ) (a : Distribution w) (i : α) :
    (w i : ℝ) * negMulLog (a i) ≤ β * ((N i : ℝ) * a i) + exp (-1) * exp (-(β * N i)) := by
  have h := negMulLog_le_exp_sub (a.nonneg i) (-1 - β * N i)
  have he : exp (-1 - β * N i) = exp (-1) * exp (-(β * N i)) := by rw [← exp_add, sub_eq_add_neg]
  calc (w i : ℝ) * negMulLog (a i) ≤ negMulLog (a i) :=
        mul_le_of_le_one_left (negMulLog_nonneg (a.nonneg i) (a.le_one i)) (weight_le_one i)
    _ ≤ _ := by linarith [a.nonneg i]

/-- The defect in the inequality `S ≤ β ⟨N⟩ + e⁻¹ Z(β)`, as a series of non-negative terms. -/
lemma hasSum_defect {β : ℝ} (hZ : Summable fun i ↦ exp (-(β * N i))) (a : FiniteMean w N) :
    HasSum (fun i ↦ β * ((N i : ℝ) * dist a i) + exp (-1) * exp (-(β * N i)) -
      (w i : ℝ) * negMulLog (dist a i))
      (β * mean a + exp (-1) * ∑' i, exp (-(β * N i)) - weightedEntropy (dist a)) :=
  (((hasSum_mean a).mul_left β).add (hZ.hasSum.mul_left _)).sub (hasSum_weightedEntropy _)

/-- The entropy at a given mean: `S(a) ≤ β ⟨N⟩(a) + e⁻¹ Z(β)` if the partition function
`Z(β) = ∑ᵢ e^(-β Nᵢ)` is finite. -/
theorem weightedEntropy_le {β : ℝ} (hZ : Summable fun i ↦ exp (-(β * N i)))
    (a : FiniteMean w N) :
    weightedEntropy (dist a) ≤ β * mean a + exp (-1) * ∑' i, exp (-(β * N i)) :=
  sub_nonneg.1 ((hasSum_defect hZ a).nonneg fun i ↦ sub_nonneg.2 (entropyTerm_le β _ i))

/-- `β ⟨N⟩ - S` is lower semicontinuous for the mixing distance. -/
lemma eventually_lt_mean_sub_weightedEntropy {β : ℝ}
    (hZ : Summable fun i ↦ exp (-(β * N i))) {u : ι → FiniteMean w N} {a : FiniteMean w N}
    (hD : Tendsto (fun n ↦ mixingDistance (dist (u n)) (dist a)) l (𝓝 0)) {c : ℝ}
    (hc : c < β * mean a - weightedEntropy (dist a)) :
    ∀ᶠ n in l, c < β * mean (u n) - weightedEntropy (dist (u n)) := by
  refine (eventually_lt_of_lt_tsum (c := c + exp (-1) * ∑' i, exp (-(β * N i)))
    (fun n i ↦ sub_nonneg.2 (entropyTerm_le β (dist (u n)) i)) (fun n ↦ hasSum_defect hZ (u n))
    (hasSum_defect hZ a) (fun i ↦ ?_) (by linarith)).mono fun n hn ↦ by linarith
  have h := tendsto_apply hD i
  exact (((h.const_mul _).const_mul _).add_const _).sub
    (((continuous_negMulLog.tendsto _).comp h).const_mul _)

/-! ### Convergence -/

/-- **At bounded energy** `D → 0` implies convergence in `τ_S`, if the partition function
`∑ᵢ e^(-β Nᵢ)` is finite at every temperature. -/
theorem tendsto_of_mean_le (hZ : ∀ β : ℝ, 0 < β → Summable fun i ↦ exp (-(β * N i)))
    {u : ι → FiniteMean w N} {a : Distribution w} {h : ℝ} (hN : ∀ᶠ n in l, mean (u n) ≤ h)
    (hD : Tendsto (fun n ↦ mixingDistance (dist (u n)) a) l (𝓝 0)) :
    Tendsto (fun n ↦ dist (u n)) l (𝓝 a) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨a, rfl⟩ : ∃ a' : FiniteMean w N, dist a' = a :=
    ⟨mk a (mem_finiteMeans_of_tendsto hN hD), rfl⟩
  refine DiscreteClassical.tendsto_iff.2 ⟨hD, tendsto_order.2
    ⟨fun c hc ↦ eventually_lt_weightedEntropy hD hc, fun c hc ↦ ?_⟩⟩
  -- `S(uₙ) < S(a) + β (⟨N⟩(uₙ) - ⟨N⟩(a)) + ε ≤ S(a) + β h + ε`
  obtain ⟨n, hn⟩ := hN.exists
  have hh : 0 ≤ h := (mean_nonneg _).trans hn
  set ε := (c - weightedEntropy (dist a)) / 2 with hε
  have hε₀ : 0 < ε := half_pos (sub_pos.2 hc)
  have hβ : 0 < ε / (h + 1) := by positivity
  have hβh : ε / (h + 1) * h < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hN, eventually_lt_mean_sub_weightedEntropy (hZ _ hβ) hD (sub_lt_self _ hε₀)]
    with n h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ hβ.le
  have h₄ := mul_nonneg hβ.le (mean_nonneg a)
  linarith

/-- If the mean energies converge to the one of the limit, a finite partition function at one
temperature is enough. So on the distributions of finite mean of `N`, the topology of `D + |Δ⟨N⟩|`
contains `τ_S`. -/
theorem tendsto_of_tendsto_mean {β : ℝ} (hZ : Summable fun i ↦ exp (-(β * N i)))
    {u : ι → FiniteMean w N} {a : FiniteMean w N}
    (hN : Tendsto (fun n ↦ mean (u n)) l (𝓝 (mean a)))
    (hD : Tendsto (fun n ↦ mixingDistance (dist (u n)) (dist a)) l (𝓝 0)) : Tendsto u l (𝓝 a) := by
  refine FiniteMean.tendsto_iff.2 ⟨DiscreteClassical.tendsto_iff.2 ⟨hD, tendsto_order.2
    ⟨fun c hc ↦ eventually_lt_weightedEntropy hD hc, fun c hc ↦ ?_⟩⟩, hN⟩
  have hε₀ : 0 < (c - weightedEntropy (dist a)) / 2 := half_pos (sub_pos.2 hc)
  filter_upwards [(hN.const_mul β).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε₀)),
    eventually_lt_mean_sub_weightedEntropy hZ hD (sub_lt_self _ hε₀)] with n h₁ h₂
  linarith

/-! ### Dilution of a uniform distribution -/

/-- The uniform distribution on a finite set of outcomes. -/
def uniform (s : Finset α) (hs : s.Nonempty) : FiniteMean w N :=
  mk (DiscreteClassical.uniform s hs) (summable_of_ne_finset_zero (s := s) fun i hi ↦ by
    rw [uniform_apply_of_notMem hs hi, mul_zero])

/-- The mean of `N` for the uniform distribution on `s` is the average over `s`. -/
lemma mean_uniform (s : Finset α) (hs : s.Nonempty) :
    mean (uniform (w := w) (N := N) s hs) = (s.card : ℝ)⁻¹ * ∑ i ∈ s, (N i : ℝ) := by
  rw [mean, tsum_eq_sum (s := s) fun i hi ↦ by
    rw [uniform, dist_mk, uniform_apply_of_notMem hs hi, mul_zero], Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uniform, dist_mk, uniform_apply_of_mem hs hi, mul_comm]

lemma mean_uniform_le {s : Finset α} (hs : s.Nonempty) {C : ℝ} (hC : ∀ i ∈ s, (N i : ℝ) ≤ C) :
    mean (uniform (w := w) (N := N) s hs) ≤ C := by
  have h₀ : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [mean_uniform, inv_mul_le_iff₀ h₀]
  simpa using Finset.sum_le_card_nsmul s (fun i ↦ (N i : ℝ)) C hC

variable [DecidableEq α]

/-- The outcome `i` has the probability `1 - 1/(n+1)`, and the outcomes in `s` share the rest
equally. -/
def dilute (i : α) (s : Finset α) (hs : s.Nonempty) (n : ℕ) : FiniteMean w N :=
  mix (σ (natInv n)) (point i) (uniform s hs)

@[simp] lemma dist_dilute (i : α) (s : Finset α) (hs : s.Nonempty) (n : ℕ) :
    dist (dilute (w := w) (N := N) i s hs n) = DiscreteClassical.dilute i s hs n := dist_mix _ _ _

lemma mean_dilute (i : α) (s : Finset α) (hs : s.Nonempty) (n : ℕ) :
    mean (dilute (w := w) (N := N) i s hs n) =
      (1 - ((n : ℝ) + 1)⁻¹) * N i + ((n : ℝ) + 1)⁻¹ * mean (uniform (w := w) (N := N) s hs) := by
  rw [dilute, mean_mix, mean_point, symm_symm, coe_symm_eq, coe_natInv]

/-! ### Every temperature is needed -/

omit [DecidableEq α] in
/-- If, for large `n`, at most `e^(c n)` outcomes have `N ≤ n`, the partition function is finite for
`β > c`. -/
lemma summable_exp_of_card_le {c β : ℝ} (hc : 0 < c) (hcβ : c < β) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, ∀ s : Finset α, (∀ i ∈ s, N i ≤ n) → (s.card : ℝ) ≤ exp (c * n)) :
    Summable fun i ↦ exp (-(β * N i)) := by
  classical
  -- `k i` is the first integer from `n₀` on with `N i ≤ k i`
  set k : α → ℕ := fun i ↦ max ⌈N i⌉₊ n₀ with hk
  have hβ : 0 < β := hc.trans hcβ
  have hNk (i : α) : N i ≤ k i := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hkN (i : α) : (k i : ℝ) ≤ N i + (1 + n₀) := by
    have h₁ : (⌈N i⌉₊ : ℝ) < N i + 1 := by exact_mod_cast Nat.ceil_lt_add_one zero_le
    have h₂ := (N i).2
    rw [hk, Nat.cast_max]
    exact max_le (by linarith [n₀.cast_nonneg (α := ℝ)]) (by linarith)
  have hgeo : Summable fun n : ℕ ↦ exp (β * (1 + n₀)) * exp (-(β - c)) ^ n :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))).mul_left _
  refine summable_of_sum_le (c := ∑' n : ℕ, exp (β * (1 + n₀)) * exp (-(β - c)) ^ n)
    (fun _ ↦ (exp_pos _).le) fun s ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image k) fun i hi ↦ Finset.mem_image_of_mem k hi]
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (hgeo.sum_le_tsum (s.image k) fun n _ ↦ by positivity)
  have hcard : ((s.filter fun i ↦ k i = n).card : ℝ) ≤ exp (c * n) := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hn
    refine h _ (le_max_right _ _) _ fun i hi ↦ ?_
    exact (hNk i).trans_eq (congrArg _ (Finset.mem_filter.1 hi).2)
  calc ∑ i ∈ s with k i = n, exp (-(β * N i))
      ≤ ∑ i ∈ s with k i = n, exp (β * (1 + n₀) - β * n) := by
        refine Finset.sum_le_sum fun i hi ↦ exp_le_exp.2 ?_
        rw [← (Finset.mem_filter.1 hi).2]
        nlinarith [mul_le_mul_of_nonneg_left (hkN i) hβ.le]
    _ = (s.filter fun i ↦ k i = n).card * exp (β * (1 + n₀) - β * n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ exp (c * n) * exp (β * (1 + n₀) - β * n) := by gcongr
    _ = exp (β * (1 + n₀)) * exp (-(β - c)) ^ n := by
        rw [← exp_natCast_mul, ← exp_add, ← exp_add]
        ring_nf

/-- If the partition function is infinite at the inverse temperature `β > 0`, there are
distributions of bounded mean that tend to a point mass for `D`, but whose entropies are bounded
below by a positive number. -/
theorem exists_mean_le_le_weightedEntropy {β : ℝ} (hβ : 0 < β)
    (hZ : ¬ Summable fun i ↦ exp (-(β * N i))) {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    ∃ (i : α) (u : ℕ → FiniteMean w N), (∀ n, mean (u n) ≤ N i + 1) ∧
      Tendsto (fun n ↦ mixingDistance (dist (u n)) (pointMass i)) atTop (𝓝 0) ∧
      ∀ n, c * (β / 4) ≤ weightedEntropy (dist (u n)) := by
  obtain ⟨i⟩ : Nonempty α := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hZ .of_finite
  -- infinitely many `n` have more than `e^(β n / 2)` outcomes with `N ≤ n`
  have key (m : ℕ) : ∃ n ≥ m + 1, ∃ s : Finset α, (∀ j ∈ s, N j ≤ n) ∧
      exp (β / 2 * n) < s.card := by
    by_contra! h
    exact hZ (summable_exp_of_card_le (half_pos hβ) (half_lt_self hβ) h)
  choose k hk s hs hcard using key
  have hne (m : ℕ) : (s m).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast (exp_pos _).trans (hcard m))
  refine ⟨i, fun m ↦ dilute i (s m) (hne m) (k m), fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · have hp : 0 < ((k m : ℝ) + 1)⁻¹ := by positivity
    have h₁ := mean_uniform_le (w := w) (N := N) (hne m) (C := k m)
      fun j hj ↦ by exact_mod_cast hs m j hj
    have h₂ : ((k m : ℝ) + 1)⁻¹ * k m ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [mean_dilute]
    linarith [mul_le_mul_of_nonneg_left h₁ hp.le, mul_nonneg hp.le (N i).coe_nonneg]
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_dilute, one_div]
    refine (mixingDistance_dilute_le _ _).trans (inv_anti₀ (by positivity) ?_)
    have : (m : ℝ) + 1 ≤ k m := by exact_mod_cast hk m
    linarith
  · rw [dist_dilute]
    refine le_trans ?_ (le_weightedEntropy_dilute (hne m) (k m) hw)
    have hk₁ : (1 : ℝ) ≤ k m := by exact_mod_cast le_of_add_le_right (hk m)
    have hlog : β / 2 * k m ≤ log (s m).card :=
      (le_log_iff_exp_le ((exp_pos _).trans (hcard m))).2 (hcard m).le
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hlog) hc.le
    nlinarith

omit [DecidableEq α] in
/-- `D → 0` implies convergence in `τ_S` on all sets of bounded mean of `N` if and only if the
partition function is finite at every temperature, for weights bounded below by a positive number.
-/
theorem forall_summable_exp_iff {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    (∀ β : ℝ, 0 < β → Summable fun i ↦ exp (-(β * N i))) ↔
      ∀ (u : ℕ → FiniteMean w N) (a : Distribution w) (h : ℝ), (∀ n, mean (u n) ≤ h) →
        Tendsto (fun n ↦ mixingDistance (dist (u n)) a) atTop (𝓝 0) →
          Tendsto (fun n ↦ dist (u n)) atTop (𝓝 a) := by
  classical
  refine ⟨fun hZ u a h hN hD ↦ tendsto_of_mean_le hZ (.of_forall hN) hD, fun H β hβ ↦ ?_⟩
  by_contra hZ
  obtain ⟨i, u, hN, hD, hS⟩ := exists_mean_le_le_weightedEntropy hβ hZ hc hw
  have := ge_of_tendsto' (DiscreteClassical.tendsto_iff.1 (H u _ _ hN hD)).2 hS
  rw [weightedEntropy_pointMass] at this
  exact this.not_gt (by positivity)

end FiniteMean

/-! ### A system with a highest temperature -/

/-- The states of a system with `2ʲ` states of the energy `j ε`, for every `j`: pairs of `j` and the
number of the state. -/
abbrev DoublingLevels : Type := Σ j : ℕ, Fin (2 ^ j)

namespace DoublingLevels

/-- The energy `j ε`. -/
def energy (ε : ℝ≥0) (x : DoublingLevels) : ℝ≥0 := x.1 * ε

/-- The states of the energy `j ε`. -/
def level (j : ℕ) : Finset DoublingLevels := Finset.univ.map (.sigmaMk j)

@[simp] lemma card_level (j : ℕ) : (level j).card = 2 ^ j := by simp [level]

lemma mem_level {j : ℕ} {x : DoublingLevels} : x ∈ level j ↔ x.1 = j := by
  obtain ⟨i, a⟩ := x
  simp only [level, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.sigmaMk_apply]
  refine ⟨fun ⟨_, h⟩ ↦ (congrArg Sigma.fst h).symm, ?_⟩
  rintro rfl
  exact ⟨a, rfl⟩

lemma level_nonempty (j : ℕ) : (level j).Nonempty := Finset.card_pos.1 (by simp)

/-- The state of the energy `0`. -/
def ground : DoublingLevels := ⟨0, 0⟩

lemma ground_notMem_level (n : ℕ) : ground ∉ level (n + 1) := by simp [mem_level, ground]

/-- The partition function is `∑ⱼ 2ʲ e^(-β ε j)`. It is finite only for `β ε > log 2`, so there is a
highest temperature. -/
theorem summable_exp_iff (ε : ℝ≥0) (β : ℝ) :
    (Summable fun x ↦ exp (-(β * energy ε x))) ↔ log 2 < β * ε := by
  have h (j : ℕ) : ∑ a : Fin (2 ^ j), exp (-(β * energy ε ⟨j, a⟩)) = exp (log 2 - β * ε) ^ j := by
    rw [← exp_natCast_mul, mul_sub, sub_eq_add_neg, exp_add, mul_comm _ (log 2), exp_mul,
      exp_log two_pos, rpow_natCast]
    simp [energy]
    ring_nf
  rw [summable_sigma_of_nonneg fun _ ↦ (exp_pos _).le]
  simp only [tsum_fintype, h, summable_geometric_iff_norm_lt_one, norm_of_nonneg (exp_pos _).le,
    exp_lt_one_iff, sub_neg]
  exact and_iff_right fun _ ↦ .of_finite

/-- The ground state, replaced with the probability `1/n` by one of the `2ⁿ` states of the energy
`n ε`, where `n` stands for the `n + 1` of Lean. -/
def heat (ε : ℝ≥0) (n : ℕ) : FiniteMean (1 : DoublingLevels → Ioc (0 : ℝ) 1) (energy ε) :=
  .dilute ground (level (n + 1)) (level_nonempty _) n

open FiniteMean

/-- The mean energy is `ε` for every `n`. -/
theorem mean_heat (ε : ℝ≥0) (n : ℕ) : mean (heat ε n) = ε := by
  have h : ∑ x ∈ level (n + 1), (energy ε x : ℝ) = 2 ^ (n + 1) * ((n + 1) * ε) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [energy, mem_level.1 hx], Finset.sum_const,
      card_level]
    simp
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [heat, mean_dilute, mean_uniform, h, card_level]
  simp [energy, ground]
  field_simp

/-- `D = 1/n`. -/
lemma mixingDistance_heat (ε : ℝ≥0) (n : ℕ) :
    mixingDistance (dist (heat ε n)) (pointMass ground) = ((n : ℝ) + 1)⁻¹ := by
  rw [heat, dist_dilute, mixingDistance_dilute _ _ (ground_notMem_level n)]

/-- `S = I(1/n) + log 2`. -/
lemma weightedEntropy_heat (ε : ℝ≥0) (n : ℕ) :
    weightedEntropy (dist (heat ε n)) = binEntropy ((n : ℝ) + 1)⁻¹ + log 2 := by
  rw [heat, dist_dilute, weightedEntropy_dilute _ _ (ground_notMem_level n), card_level,
    inv_mul_log_two_pow]

/-- `D → 0`. -/
lemma tendsto_mixingDistance_heat (ε : ℝ≥0) :
    Tendsto (fun n ↦ mixingDistance (dist (heat ε n)) (pointMass ground)) atTop (𝓝 0) := by
  simpa only [mixingDistance_heat, coe_natInv] using tendsto_natInv

/-- The entropy tends to one bit, not to the entropy zero of the ground state. -/
theorem tendsto_weightedEntropy_heat (ε : ℝ≥0) :
    Tendsto (fun n ↦ weightedEntropy (dist (heat ε n))) atTop (𝓝 (log 2)) := by
  simp only [weightedEntropy_heat]
  simpa using ((binEntropy_continuous.tendsto 0).comp tendsto_natInv).add_const (log 2)

/-- At the bounded mean energy `ε`, the distributions tend to the ground state for `D`, but not in
`τ_S`. -/
theorem not_tendsto_heat (ε : ℝ≥0) :
    ¬ Tendsto (fun n ↦ dist (heat ε n)) atTop (𝓝 (pointMass ground)) := fun h ↦ by
  have := tendsto_nhds_unique (DiscreteClassical.tendsto_iff.1 h).2 (tendsto_weightedEntropy_heat ε)
  rw [weightedEntropy_pointMass] at this
  exact (log_pos one_lt_two).ne this

end DoublingLevels

end EnsembleSpace.DiscreteClassical
