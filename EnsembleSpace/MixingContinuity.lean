/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance

/-!
# The entropy of a mixture is continuous for the mixing distance and the entropy

Let `X` be a convex space with a function `S : X → ℝ` that satisfies the two entropy inequalities

`p S(a) + p̄ S(b) ≤ S(p a + p̄ b) ≤ I(p) + p S(a) + p̄ S(b)`.

No topology is given. The mixing distance `D` uses the convex structure only. We show that the
topology of `D(a, b) + |S(a) - S(b)|` makes mixing continuous. So this topology satisfies the axioms
of an ensemble space if it is second countable and `S` satisfies the remaining entropy axioms
(`EnsembleSpace.ofNhdsEqComap`). This is the general part of Theorem 18 (a) of the note on ensemble
space completeness (`book-problems/ES4/ES4.tex`).

The gap `G_p(a, b) = I(p) + p S(a) + p̄ S(b) - S(p a + p̄ b)` lies in `[0, log 2]`. The entropy is
affine up to `I(l)`, and mixing `l a + l̄ c` with `b` is the same as mixing `p a + p̄ b` and
`p c + p̄ b` with the coefficient `l`. So the gap is also affine in `a` up to `I(l)`:

`|G_p(l a + l̄ c, b) - G_p(a, b)| ≤ I(l) + l̄ log 2`.

If `D(a, a')` is small, then `l a + l̄ c = l a' + l̄ d` with `l` near `1`, and `G_p(a, b)` is near
`G_p(a', b)`, uniformly in `p` and `b`.

## Main definitions

* `EnsembleSpace.mixingGap`: the gap in the upper variability bound.
* `EnsembleSpace.ofNhdsEqComap`: the ensemble space with the topology of `D + |ΔS|`.

## Main results

* `EnsembleSpace.exists_forall_abs_mixingGap_sub_lt`: the gap is uniformly continuous for `D`;
* `EnsembleSpace.tendsto_mixingGap`: the gap converges if the parts converge for `D`;
* `EnsembleSpace.continuous_entropy_mix`: the entropy of a mixture is continuous;
* `EnsembleSpace.eq_of_mixingDistance_eq_zero_of_entropy`: `D(a, b) = 0` only for `a = b`.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-- `l (p a + p̄ b) + l̄ (p c + p̄ d) = p (l a + l̄ c) + p̄ (l b + l̄ d)`. -/
lemma mix_mix_mix_comm (l p : I) (a b c d : X) :
    mix l (mix p a b) (mix p c d) = mix p (mix l a c) (mix l b d) := by
  have key : mix l (mix p (pt a) (pt b)) (mix p (pt c) (pt d)) =
      mix p (mix l (pt a) (pt c)) (mix l (pt b) (pt d)) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_mix]
    module
  simpa [sConvexComb_mix] using congrArg sConvexComb key

/-- The gap `I(p) + p S(a) + p̄ S(b) - S(p a + p̄ b)` in the upper variability bound. -/
def mixingGap (S : X → ℝ) (p : I) (a b : X) : ℝ :=
  binEntropy p + p * S a + σ p * S b - S (mix p a b)

lemma mixingGap_symm (S : X → ℝ) (p : I) (a b : X) :
    mixingGap S p a b = mixingGap S (σ p) b a := by
  rw [mixingGap, mixingGap, ← mix_symm, symm_symm, coe_symm_eq, binEntropy_one_sub]
  ring

/-- The bound `I(l) + (1 - l) log 2` for the change of the gap under a contamination `1 - l`. -/
def gapBound (l : ℝ) : ℝ := binEntropy l + (1 - l) * log 2

lemma continuous_gapBound : Continuous gapBound := by unfold gapBound; fun_prop

@[simp] lemma gapBound_one : gapBound 1 = 0 := by simp [gapBound]

section Entropy

variable {S : X → ℝ} (hge : ∀ (p : I) (a b : X), p * S a + σ p * S b ≤ S (mix p a b))
  (hle : ∀ (p : I) (a b : X), S (mix p a b) ≤ binEntropy p + p * S a + σ p * S b)

include hle in
lemma mixingGap_nonneg (p : I) (a b : X) : 0 ≤ mixingGap S p a b := sub_nonneg.2 (hle p a b)

include hge in
lemma mixingGap_le_log_two (p : I) (a b : X) : mixingGap S p a b ≤ log 2 := by
  have := hge p a b
  have := binEntropy_le_log_two (p := p)
  rw [mixingGap]
  linarith

include hge hle

/-- The gap is affine in the first argument up to `I(l)`. -/
lemma abs_mixingGap_mix_sub_le (l p : I) (a b c : X) :
    |mixingGap S p (mix l a c) b - mixingGap S p a b| ≤ gapBound l := by
  have hm : mix p (mix l a c) b = mix l (mix p a b) (mix p c b) := by
    rw [mix_mix_mix_comm, mix_self]
  -- `S(l a + l̄ c) = l S(a) + l̄ S(c) + δ` and the same for the mixtures with `b`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = S (mix l a c) - (l * S a + σ l * S c) := ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = S (mix l (mix p a b) (mix p c b)) -
    (l * S (mix p a b) + σ l * S (mix p c b)) := ⟨_, rfl⟩
  have h₀ : 0 ≤ δ := by linarith [hge l a c]
  have h₁ : δ ≤ binEntropy l := by linarith [hle l a c]
  have h₂ : 0 ≤ δ' := by linarith [hge l (mix p a b) (mix p c b)]
  have h₃ : δ' ≤ binEntropy l := by linarith [hle l (mix p a b) (mix p c b)]
  have key : mixingGap S p (mix l a c) b - mixingGap S p a b =
      (1 - l) * (mixingGap S p c b - mixingGap S p a b) + p * δ - δ' := by
    rw [mixingGap, hm, hδ, hδ', mixingGap, mixingGap]
    simp only [coe_symm_eq]
    ring
  have h₄ : 0 ≤ (p : ℝ) * δ := mul_nonneg p.2.1 h₀
  have h₅ : (p : ℝ) * δ ≤ binEntropy l := (mul_le_of_le_one_left h₀ p.2.2).trans h₁
  have h₆ : |(1 - (l : ℝ)) * (mixingGap S p c b - mixingGap S p a b)| ≤ (1 - l) * log 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 l.2.2)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (sub_nonneg.2 l.2.2)
    · linarith [mixingGap_nonneg hle p c b, mixingGap_le_log_two hge p a b]
    · linarith [mixingGap_nonneg hle p a b, mixingGap_le_log_two hge p c b]
  rw [key, gapBound]
  have := abs_le.1 h₆
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The gap is uniformly continuous for the mixing distance in the first argument, uniformly in the
coefficient and in the second argument. -/
theorem exists_forall_abs_mixingGap_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a a' : X, mixingDistance a a' < δ → ∀ (p : I) (b : X),
      |mixingGap S p a b - mixingGap S p a' b| < ε := by
  have h : ContinuousAt (fun k : ℝ ↦ gapBound (1 + k)⁻¹) 0 :=
    continuous_gapBound.continuousAt.comp
      ((continuousAt_const.add continuousAt_id).inv₀ (by simp))
  have h' : ∀ᶠ k in 𝓝 (0 : ℝ), gapBound (1 + k)⁻¹ < ε / 2 :=
    h.eventually_lt continuousAt_const (by simpa using half_pos hε)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h'
  refine ⟨δ, hδ, fun a a' haa' p b ↦ ?_⟩
  obtain ⟨k, hk, hkδ, c, d, hcd⟩ := exists_hides_lt haa'
  have hb : gapBound (toI (1 + k)⁻¹) < ε / 2 := by
    rw [coe_toI_inv hk.1]
    exact H (by rwa [dist_zero_right, norm_eq_abs, abs_of_nonneg hk.1])
  have h₁ := abs_le.1 (abs_mixingGap_mix_sub_le hge hle (toI (1 + k)⁻¹) p a b c)
  have h₂ := abs_le.1 (abs_mixingGap_mix_sub_le hge hle (toI (1 + k)⁻¹) p a' b d)
  rw [dilute, dilute] at hcd
  rw [hcd] at h₁
  exact abs_lt.2 ⟨by linarith [h₁.1, h₁.2, h₂.1, h₂.2], by linarith [h₁.1, h₁.2, h₂.1, h₂.2]⟩

/-- The entropy of `p a + p̄ b` changes by at most `(p - q) |S(a) - S(b)| + I(p - q)` between the
coefficients `q ≤ p`. -/
lemma abs_entropy_mix_sub_le_of_le {p q : I} (hqp : (q : ℝ) ≤ p) (a b : X) :
    |S (mix p a b) - S (mix q a b)| ≤ |(p : ℝ) - q| * |S a - S b| + binEntropy |(p : ℝ) - q| := by
  rw [abs_of_nonneg (sub_nonneg.2 hqp)]
  have hp := p.2
  have hq := q.2
  rcases (sub_nonneg.2 (show (p : ℝ) - q ≤ 1 by linarith [hp.2, hq.1])).eq_or_lt with hw | hw
  · obtain rfl : p = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith [hp.2, hq.1])
    obtain rfl : q = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [hp.2, hq.1])
    simp
  -- both mixtures contain the same part `z` of weight `l = 1 - (p - q)`
  set l := toI (1 - ((p : ℝ) - q))
  set z := mix (toI (q / (1 - ((p : ℝ) - q)))) a b
  have hl : (l : ℝ) = 1 - (p - q) := coe_toI hw.le (by linarith)
  have hI : binEntropy (l : ℝ) = binEntropy ((p : ℝ) - q) := by rw [hl, binEntropy_one_sub]
  have h₁ := hge l z a
  have h₂ := hle l z a
  have h₃ := hge l z b
  have h₄ := hle l z b
  rw [← mix_eq_mix_mix_self_left hqp hw, hI] at h₂
  rw [← mix_eq_mix_mix_self_left hqp hw] at h₁
  rw [← mix_eq_mix_mix_self_right hqp hw, hI] at h₄
  rw [← mix_eq_mix_mix_self_right hqp hw] at h₃
  rw [coe_symm_eq, hl, sub_sub_cancel] at h₁ h₂ h₃ h₄
  have h₅ : |((p : ℝ) - q) * (S a - S b)| = ((p : ℝ) - q) * |S a - S b| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hqp)]
  have h₆ := abs_le.1 h₅.le
  exact abs_le.2 ⟨by linarith [h₆.1], by linarith [h₆.2]⟩

/-- The entropy of `p a + p̄ b` is continuous in the coefficient. -/
lemma continuous_entropy_mix_left (a b : X) : Continuous fun p : I ↦ S (mix p a b) := by
  refine continuous_iff_continuousAt.2 fun q ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun p : I ↦ |(p : ℝ) - q| * |S a - S b| + binEntropy |(p : ℝ) - q| := by
    fun_prop
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) (by simpa using h.tendsto q)
  rw [Real.dist_eq]
  rcases le_total (q : ℝ) p with hqp | hqp
  · exact abs_entropy_mix_sub_le_of_le hge hle hqp a b
  · rw [abs_sub_comm, abs_sub_comm (p : ℝ)]
    exact abs_entropy_mix_sub_le_of_le hge hle hqp a b

lemma continuous_mixingGap_left (a b : X) : Continuous fun p : I ↦ mixingGap S p a b := by
  unfold mixingGap
  exact Continuous.sub (by fun_prop) (continuous_entropy_mix_left hge hle a b)

/-- The gap converges if the coefficients converge and the parts converge for the mixing distance.
Their entropies need not converge. -/
theorem tendsto_mixingGap {ι : Type*} {f : Filter ι} {p : ι → I} {a b : ι → X} {p₀ : I}
    {a₀ b₀ : X} (hp : Tendsto p f (𝓝 p₀))
    (ha : Tendsto (fun i ↦ mixingDistance (a i) a₀) f (𝓝 0))
    (hb : Tendsto (fun i ↦ mixingDistance (b i) b₀) f (𝓝 0)) :
    Tendsto (fun i ↦ mixingGap S (p i) (a i) (b i)) f (𝓝 (mixingGap S p₀ a₀ b₀)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_forall_abs_mixingGap_sub_lt hge hle (by positivity : 0 < ε / 3)
  filter_upwards [ha.eventually_lt_const hδ, hb.eventually_lt_const hδ,
    Metric.tendsto_nhds.1 (((continuous_mixingGap_left hge hle a₀ b₀).tendsto p₀).comp hp)
      (ε / 3) (by positivity)] with i h₁ h₂ h₃
  have h₁' := abs_lt.1 (H _ _ h₁ (p i) (b i))
  have h₂' := abs_lt.1 (H _ _ h₂ (σ (p i)) a₀)
  rw [← mixingGap_symm, ← mixingGap_symm] at h₂'
  have h₃' := abs_lt.1 h₃
  simp only [Function.comp_apply] at h₃'
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [h₁'.1, h₂'.1, h₃'.1], by linarith [h₁'.2, h₂'.2, h₃'.2]⟩

/-- The entropy of a mixture converges if the coefficients converge, the parts converge for the
mixing distance, and their entropies converge. -/
theorem tendsto_entropy_mix {ι : Type*} {f : Filter ι} {p : ι → I} {a b : ι → X} {p₀ : I}
    {a₀ b₀ : X} (hp : Tendsto p f (𝓝 p₀))
    (ha : Tendsto (fun i ↦ mixingDistance (a i) a₀) f (𝓝 0))
    (hb : Tendsto (fun i ↦ mixingDistance (b i) b₀) f (𝓝 0))
    (hSa : Tendsto (fun i ↦ S (a i)) f (𝓝 (S a₀))) (hSb : Tendsto (fun i ↦ S (b i)) f (𝓝 (S b₀))) :
    Tendsto (fun i ↦ S (mix (p i) (a i) (b i))) f (𝓝 (S (mix p₀ a₀ b₀))) := by
  have hG := tendsto_mixingGap hge hle hp ha hb
  have hp' : Tendsto (fun i ↦ (p i : ℝ)) f (𝓝 p₀) := (continuous_subtypeVal.tendsto p₀).comp hp
  have hq' : Tendsto (fun i ↦ (σ (p i) : ℝ)) f (𝓝 (σ p₀)) :=
    ((continuous_subtypeVal.comp continuous_symm).tendsto p₀).comp hp
  have := ((((binEntropy_continuous.tendsto _).comp hp').add (hp'.mul hSa)).add
    (hq'.mul hSb)).sub hG
  simpa [mixingGap] using this

/-- If the entropy is continuous and `D(x, a) → 0` for `x → a`, then the entropy of a mixture is
continuous in the coefficient and in both parts. -/
theorem continuous_entropy_mix [TopologicalSpace X] (hS : Continuous S)
    (hD : ∀ a : X, Tendsto (fun x ↦ mixingDistance x a) (𝓝 a) (𝓝 0)) :
    Continuous fun q : I × X × X ↦ S (mix q.1 q.2.1 q.2.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, a₀, b₀⟩ ↦ ?_
  have ha := (continuous_fst.comp (continuous_snd (X := I) (Y := X × X))).tendsto (p₀, a₀, b₀)
  have hb := (continuous_snd.comp (continuous_snd (X := I) (Y := X × X))).tendsto (p₀, a₀, b₀)
  exact tendsto_entropy_mix hge hle (continuous_fst.tendsto (p₀, a₀, b₀)) ((hD a₀).comp ha)
    ((hD b₀).comp hb) ((hS.tendsto a₀).comp ha) ((hS.tendsto b₀).comp hb)

/-- The mixing distance separates points if the entropy is strictly concave. No topology is
needed. -/
theorem eq_of_mixingDistance_eq_zero_of_entropy
    (heq : ∀ (p : I) (a b : X), S (mix p a b) = p * S a + σ p * S b → a = b ∨ p = 0 ∨ p = 1)
    {a b : X} (h : mixingDistance a b = 0) : a = b := by
  have hhalf : (2 : ℝ)⁻¹ ∈ I := ⟨by norm_num, by norm_num⟩
  have hG : mixingGap S ⟨2⁻¹, hhalf⟩ a b = mixingGap S ⟨2⁻¹, hhalf⟩ b b := by
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, H⟩ := exists_forall_abs_mixingGap_sub_lt hge hle hε
    simpa using (H a b (h ▸ hδ) ⟨2⁻¹, hhalf⟩ b).le
  rw [mixingGap, mixingGap, mix_self] at hG
  simp only [coe_symm_eq] at hG
  rcases heq ⟨2⁻¹, hhalf⟩ a b (by simp only [coe_symm_eq]; linarith) with h | h | h
  · exact h
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact absurd (congrArg Subtype.val h) (by norm_num)

end Entropy

/-- **Theorem 18 (a)**, general part. Let `S` satisfy the entropy axioms on the convex space `X`,
and let the neighbourhoods of each point be those of `D(a, b) + |S(a) - S(b)|`. If this topology is
second countable, then `X` is an ensemble space: mixing is continuous, and the topology is `T₀`. -/
@[implicit_reducible]
def ofNhdsEqComap [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X] (S : X → ℝ)
    (hnhds : ∀ a : X, 𝓝 a = comap (fun b ↦ mixingDistance b a + |S b - S a|) (𝓝 0))
    (hge : ∀ (p : I) (a b : X), p * S a + σ p * S b ≤ S (mix p a b))
    (heq : ∀ (p : I) (a b : X), S (mix p a b) = p * S a + σ p * S b → a = b ∨ p = 0 ∨ p = 1)
    (hle : ∀ (p : I) (a b : X), S (mix p a b) ≤ binEntropy p + p * S a + σ p * S b)
    (horth : ∀ (p : I) (a b : X), 0 < (p : ℝ) → (p : ℝ) < 1 →
      S (mix p a b) = binEntropy p + p * S a + σ p * S b → IsOrthogonalFor S a b)
    (hmix : ∀ (p : I) (a b c : X), 0 < (p : ℝ) → (p : ℝ) < 1 →
      (IsOrthogonalFor S a b ∧ IsOrthogonalFor S a c ↔ IsOrthogonalFor S a (mix p b c))) :
    EnsembleSpace X :=
  have hDS (a : X) : Tendsto (fun b ↦ mixingDistance b a + |S b - S a|) (𝓝 a) (𝓝 0) :=
    tendsto_iff_comap.2 (hnhds a).le
  have hD (a : X) : Tendsto (fun x ↦ mixingDistance x a) (𝓝 a) (𝓝 0) :=
    squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun _ ↦ le_add_of_nonneg_right (abs_nonneg _)) (hDS a)
  have hS : Continuous S := continuous_iff_continuousAt.2 fun a ↦
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun _ ↦ le_add_of_nonneg_left (mixingDistance_nonneg _ _)) (hDS a))
  { toT0Space := ⟨fun a b hab ↦ by
      refine eq_of_mixingDistance_eq_zero_of_entropy hge hle heq ?_
      exact tendsto_nhds_unique (tendsto_pure_nhds (fun x ↦ mixingDistance x b) a)
        ((hD b).mono_left ((pure_le_nhds a).trans (hab : 𝓝 a = 𝓝 b).le))⟩
    nonempty := inferInstance
    continuous_mix := by
      refine continuous_iff_continuousAt.2 fun ⟨p₀, a₀, b₀⟩ ↦ ?_
      have hS' := ((continuous_entropy_mix hge hle hS hD).tendsto (p₀, a₀, b₀)).sub_const
        (S (mix p₀ a₀ b₀))
      have hp := (continuous_subtypeVal.comp (continuous_fst (X := I) (Y := X × X))).tendsto
        (p₀, a₀, b₀)
      have ha := (hD a₀).comp
        ((continuous_fst.comp (continuous_snd (X := I) (Y := X × X))).tendsto (p₀, a₀, b₀))
      have hb := (hD b₀).comp
        ((continuous_snd.comp (continuous_snd (X := I) (Y := X × X))).tendsto (p₀, a₀, b₀))
      have hlim : Tendsto (fun q : I × X × X ↦ |(q.1 : ℝ) - p₀| + p₀ * mixingDistance q.2.1 a₀ +
          σ p₀ * mixingDistance q.2.2 b₀) (𝓝 (p₀, a₀, b₀)) (𝓝 0) := by
        simpa [Function.comp_def] using (((hp.sub_const (p₀ : ℝ)).abs).add
          (ha.const_mul (p₀ : ℝ))).add (hb.const_mul (σ p₀ : ℝ))
      rw [ContinuousAt, hnhds, tendsto_comap_iff]
      simpa [Function.comp_def] using (squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
        (fun q : I × X × X ↦ mixingDistance_mix_mix_le' q.1 p₀ q.2.1 q.2.2 a₀ b₀) hlim).add hS'.abs
    entropy := S
    continuous_entropy := hS
    entropy_mix_ge := hge
    eq_of_entropy_mix_eq := heq
    entropy_mix_le := hle
    isOrthogonalFor_of_eq := fun p a b h₀ h₁ ↦ horth p a b h₀ h₁
    isOrthogonalFor_mix_iff := fun p a b c h₀ h₁ ↦ hmix p a b c h₀ h₁ }

end EnsembleSpace
