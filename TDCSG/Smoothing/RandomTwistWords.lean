/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RandomTwist

/-!
# Finite-word stopping estimates

The first target visit is retained as an absorbing state. The resulting
finite-word estimates give both tails of a first-hit distribution, without
a measure or a limiting process on infinite words.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace TDCSG.Smoothing.RandomTwist

variable {E : Type*} {p : ℝ} {a b : E → E}

/-- Mean of a real test over all words of length `n` with independent letter weights. -/
def mean (p : ℝ) (a b : E → E) (F : E → ℝ) : ℕ → E → ℝ
  | 0 => F
  | n + 1 => average p a b (mean p a b F n)

@[simp] theorem mean_zero (F : E → ℝ) : mean p a b F 0 = F := rfl

theorem mean_succ (F : E → ℝ) (n : ℕ) :
    mean p a b F (n + 1) = average p a b (mean p a b F n) := rfl

theorem mean_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {F G : E → ℝ} (h : F ≤ G)
    (n : ℕ) : mean p a b F n ≤ mean p a b G n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (a x)) hp)
      (mul_le_mul_of_nonneg_left (ih (b x)) (sub_nonneg.mpr hp'))

theorem mean_const (c : ℝ) (n : ℕ) (x : E) : mean p a b (fun _ ↦ c) n x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [mean_succ, average, ih, ih]; ring

theorem mean_add (F G : E → ℝ) (n : ℕ) (x : E) :
    mean p a b (F + G) n x = mean p a b F n x + mean p a b G n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [mean_succ, mean_succ, mean_succ, average, average, average, ih, ih]; ring

theorem mean_mul (c : ℝ) (F : E → ℝ) (n : ℕ) (x : E) :
    mean p a b (fun y ↦ c * F y) n x = c * mean p a b F n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [mean_succ, mean_succ, average, average, ih, ih]; ring

/-- Sum of the means from time zero through the step before `L`.
Its one-step drift is the total drift over an `L`-step block. -/
def sumMean (p : ℝ) (a b : E → E) (F : E → ℝ) (L : ℕ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range L, mean p a b F j x

theorem drift_sumMean_eq (F : E → ℝ) (L : ℕ) (x : E) :
    drift p a b (sumMean p a b F L) x = mean p a b F L x - F x := by
  induction L with
  | zero => simp [sumMean, drift, average]
  | succ L ih =>
    have hs (y : E) : sumMean p a b F (L + 1) y =
        sumMean p a b F L y + mean p a b F L y := Finset.sum_range_succ _ _
    simp only [drift, average] at ih
    simp only [drift, average, hs, mean_succ]
    linear_combination ih

theorem mean_mapsTo_le_const (hp : 0 ≤ p) (hp' : p ≤ 1) {s : Set E}
    (ha : MapsTo a s s) (hb : MapsTo b s s) {F : E → ℝ} {B : ℝ}
    (hF : ∀ x ∈ s, F x ≤ B) (n : ℕ) {x : E} (hx : x ∈ s) :
    mean p a b F n x ≤ B := by
  induction n generalizing x with
  | zero => exact hF x hx
  | succ n ih =>
    rw [mean_succ, average]
    calc
      _ ≤ p * B + (1 - p) * B :=
        add_le_add (mul_le_mul_of_nonneg_left (ih (ha hx)) hp)
          (mul_le_mul_of_nonneg_left (ih (hb hx)) (sub_nonneg.mpr hp'))
      _ = _ := by ring

/-- Stop moving once the state lies in `s`. -/
noncomputable def absorb (s : Set E) (a : E → E) (x : E) : E := by
  classical
  exact if x ∈ s then x else a x

@[simp] theorem absorb_of_mem {s : Set E} {x : E} (hx : x ∈ s) : absorb s a x = x := by
  classical
  simp [absorb, hx]

@[simp] theorem absorb_of_notMem {s : Set E} {x : E} (hx : x ∉ s) :
    absorb s a x = a x := by
  classical
  simp [absorb, hx]

/-- Probability that some prefix of a word of length `n`, including
the empty prefix, sends `x` into the target. -/
noncomputable def hitProbability (p : ℝ) (a b : E → E) (s : Set E) (n : ℕ) (x : E) : ℝ :=
  mean p (absorb s a) (absorb s b) (s.indicator fun _ ↦ 1) n x

theorem hitProbability_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Set E) (n : ℕ) (x : E) :
    0 ≤ hitProbability p a b s n x := by
  rw [hitProbability, ← mean_const (p := p) (a := absorb s a) (b := absorb s b) 0 n x]
  exact mean_mono hp hp' (fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y) n x

theorem hitProbability_le_one (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Set E) (n : ℕ) (x : E) :
    hitProbability p a b s n x ≤ 1 := by
  calc
    _ ≤ mean p (absorb s a) (absorb s b) (fun _ ↦ 1) n x :=
      mean_mono hp hp' (fun y ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) y) n x
    _ = _ := mean_const 1 n x

@[simp] theorem mean_absorb_of_mem (s : Set E) (F : E → ℝ) (n : ℕ) {x : E} (hx : x ∈ s) :
    mean p (absorb s a) (absorb s b) F n x = F x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean_succ, average, absorb_of_mem hx, absorb_of_mem hx, ih]
    ring

@[simp] theorem hitProbability_of_mem (s : Set E) (n : ℕ) {x : E} (hx : x ∈ s) :
    hitProbability p a b s n x = 1 := by
  simp [hitProbability, hx]

theorem hitProbability_succ_of_notMem (s : Set E) (n : ℕ) {x : E} (hx : x ∉ s) :
    hitProbability p a b s (n + 1) x = average p a b (hitProbability p a b s n) x := by
  simp [hitProbability, mean_succ, average, hx]

/-- An upper drift bound and a test large on the target bound early hitting. -/
theorem mul_hitProbability_le (hp : 0 ≤ p) (hp' : p ≤ 1) {s : Set E} {F : E → ℝ}
    {M C : ℝ} (hF : ∀ x, 0 ≤ F x) (hM : ∀ x ∈ s, M ≤ F x) (hC : 0 ≤ C)
    (hD : ∀ x ∉ s, drift p a b F x ≤ C) (n : ℕ) (x : E) :
    M * hitProbability p a b s n x ≤ F x + (n : ℝ) * C := by
  rw [hitProbability, ← mean_mul]
  refine (mean_mono hp hp' (G := F) (fun y ↦ ?_) n x).trans ?_
  · by_cases hy : y ∈ s <;> simp [hy, hF, hM]
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      by_cases hx : x ∈ s
      · rw [mean_absorb_of_mem s F _ hx]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC)
      · rw [mean_succ, average, absorb_of_notMem hx, absorb_of_notMem hx]
        calc
          _ ≤ p * (F (a x) + (n : ℝ) * C) + (1 - p) * (F (b x) + (n : ℝ) * C) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
              (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp'))
          _ ≤ _ := by
            have hd := hD x hx
            rw [drift, average] at hd
            push_cast
            linear_combination hd

/-- A uniform positive drift until hitting forces a lower bound on the
increase of the stopped mean in terms of the probability of still waiting. -/
theorem mul_survivalProbability_le_mean_sub (hp : 0 ≤ p) (hp' : p ≤ 1)
    {s : Set E} {F : E → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ x ∉ s, δ ≤ drift p a b F x) (n : ℕ) (x : E) :
    (n : ℝ) * δ * (1 - hitProbability p a b s n x) ≤
      mean p (absorb s a) (absorb s b) F n x - F x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    by_cases hx : x ∈ s
    · simp [hx]
    · have hd := hD x hx
      rw [drift, average] at hd
      have h₀ := mul_le_mul_of_nonneg_left (ih (a x)) hp
      have h₁ := mul_le_mul_of_nonneg_left (ih (b x)) (sub_nonneg.mpr hp')
      have hh := mul_nonneg hδ (hitProbability_nonneg (a := a) (b := b) hp hp' s (n + 1) x)
      rw [hitProbability_succ_of_notMem s n hx, average] at hh ⊢
      rw [mean_succ, average, absorb_of_notMem hx, absorb_of_notMem hx]
      push_cast
      linear_combination h₀ + h₁ + hd + hh

/-- A test with positive drift before hitting and bounded by `B` up to
the first overshoot bounds the probability of a late first visit. -/
theorem mul_survivalProbability_le (hp : 0 ≤ p) (hp' : p ≤ 1) {s : Set E} {F : E → ℝ}
    {δ B : ℝ} (hδ : 0 ≤ δ) (hD : ∀ x ∉ s, δ ≤ drift p a b F x)
    (hB : ∀ x ∉ s, F x ≤ B ∧ F (a x) ≤ B ∧ F (b x) ≤ B)
    (n : ℕ) {x : E} (hx : x ∉ s) :
    (n : ℝ) * δ * (1 - hitProbability p a b s n x) ≤ B - F x := by
  refine (mul_survivalProbability_le_mean_sub hp hp' hδ hD n x).trans ?_
  let K := {y : E | F y ≤ B}
  have hmaps (c : E → E) (hc : ∀ y ∉ s, F (c y) ≤ B) : MapsTo (absorb s c) K K := by
    intro y hy
    by_cases hys : y ∈ s
    · simpa [hys] using hy
    · rw [absorb_of_notMem hys]
      exact hc y hys
  exact sub_le_sub_right (mean_mapsTo_le_const hp hp'
    (hmaps a fun y hy ↦ (hB y hy).2.1) (hmaps b fun y hy ↦ (hB y hy).2.2)
    (fun y hy ↦ hy) n ((hB x hx).1 : x ∈ K)) _

/-- Positive block drift bounds late hitting along the original one-step chain,
using the sum of the means before the end of the block as the test. -/
theorem mul_survivalProbability_le_of_block_drift (hp : 0 ≤ p) (hp' : p ≤ 1)
    {s : Set E} {F : E → ℝ} {δ B : ℝ} {L : ℕ} (hδ : 0 ≤ δ)
    (hD : ∀ x ∉ s, δ ≤ mean p a b F L x - F x)
    (hB : ∀ x ∉ s, sumMean p a b F L x ≤ B ∧ sumMean p a b F L (a x) ≤ B ∧
      sumMean p a b F L (b x) ≤ B) (n : ℕ) {x : E} (hx : x ∉ s) :
    (n : ℝ) * δ * (1 - hitProbability p a b s n x) ≤ B - sumMean p a b F L x :=
  mul_survivalProbability_le hp hp' hδ
    (fun y hy ↦ (drift_sumMean_eq F L y).symm ▸ hD y hy) hB n hx

/-- A test decreasing at a uniform rate on a band bounds the probability
that no boundary has yet been reached. -/
theorem mul_survivalProbability_le_of_neg_drift (hp : 0 ≤ p) (hp' : p ≤ 1)
    {s : Set E} {F : E → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hF : ∀ x, 0 ≤ F x)
    (hD : ∀ x ∉ s, drift p a b F x ≤ -δ) (n : ℕ) {x : E} (hx : x ∉ s) :
    (n : ℝ) * δ * (1 - hitProbability p a b s n x) ≤ F x := by
  have hd (y : E) (hy : y ∉ s) : δ ≤ drift p a b (-F) y := by
    have hd := hD y hy
    simp only [drift, average, Pi.neg_apply, mul_neg] at hd ⊢
    linarith
  have hb (y : E) (_hy : y ∉ s) : (-F) y ≤ 0 ∧ (-F) (a y) ≤ 0 ∧ (-F) (b y) ≤ 0 := by
    simpa using ⟨hF y, hF (a y), hF (b y)⟩
  simpa using mul_survivalProbability_le hp hp' hδ hd hb n hx

/-- With two boundaries, stopping at either can only reduce the
probability of observing the first boundary. -/
theorem mean_indicator_absorb_union_le_hitProbability (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s t : Set E) (n : ℕ) (x : E) :
    mean p (absorb (s ∪ t) a) (absorb (s ∪ t) b) (s.indicator fun _ ↦ 1) n x ≤
      hitProbability p a b s n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hs : x ∈ s
    · simp [hs, show x ∈ s ∪ t from Or.inl hs]
    · by_cases ht : x ∈ t
      · rw [mean_absorb_of_mem _ _ _ (show x ∈ s ∪ t from Or.inr ht), indicator_of_notMem hs]
        exact hitProbability_nonneg hp hp' s _ x
      · have hn : x ∉ s ∪ t := by simp [hs, ht]
        rw [mean_succ, hitProbability_succ_of_notMem s n hs, average, average,
          absorb_of_notMem hn, absorb_of_notMem hn]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp'))

/-- A negative-drift test before either boundary bounds the probability of
observing the outer boundary first by the starting value divided by the
minimum value at that boundary. -/
theorem mul_mean_indicator_absorb_union_le (hp : 0 ≤ p) (hp' : p ≤ 1) {s t : Set E}
    {F : E → ℝ} {M : ℝ} (hF : ∀ x, 0 ≤ F x) (hM : ∀ x ∈ t, M ≤ F x)
    (hD : ∀ x ∉ s ∪ t, drift p a b F x ≤ 0) (n : ℕ) (x : E) :
    M * mean p (absorb (s ∪ t) a) (absorb (s ∪ t) b) (t.indicator fun _ ↦ 1) n x ≤ F x := by
  rw [← mean_mul]
  refine (mean_mono hp hp' (G := F) (fun y ↦ ?_) n x).trans ?_
  · by_cases hy : y ∈ t <;> simp [hy, hF, hM]
  · induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      by_cases hx : x ∈ s ∪ t
      · rw [mean_absorb_of_mem _ _ _ hx]
      · rw [mean_succ, average, absorb_of_notMem hx, absorb_of_notMem hx]
        exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp'))).trans (sub_nonpos.mp (hD x hx))

/-- A nonnegative test with uniformly negative drift before reaching either
of two boundaries gives a finite-word upper bound on missing the inner one. -/
theorem one_sub_hitProbability_le_of_neg_drift (hp : 0 ≤ p) (hp' : p ≤ 1)
    {s t : Set E} (hst : Disjoint s t) {F : E → ℝ} {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hF : ∀ x, 0 ≤ F x) (ht : ∀ x ∈ t, M ≤ F x)
    (hD : ∀ x ∉ s ∪ t, drift p a b F x ≤ -δ) {n : ℕ} (hn : 0 < n) {x : E}
    (hx : x ∉ s ∪ t) :
    1 - hitProbability p a b s n x ≤ F x / ((n : ℝ) * δ) + F x / M := by
  have hu : ((s ∪ t).indicator fun _ ↦ (1 : ℝ)) =
      (s.indicator fun _ ↦ 1) + (t.indicator fun _ ↦ 1) := by
    ext y
    by_cases hys : y ∈ s
    · have hyt : y ∉ t := fun hy ↦ Set.disjoint_left.mp hst hys hy
      simp [hys, hyt]
    · by_cases hyt : y ∈ t <;> simp [hys, hyt]
  have h₀ := mul_survivalProbability_le_of_neg_drift hp hp' hδ.le hF hD n hx
  have hn' : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn) hδ
  have h₁ : 1 - hitProbability p a b (s ∪ t) n x ≤ F x / ((n : ℝ) * δ) := by
    apply (le_div_iff₀ hn').mpr
    rwa [mul_comm]
  rw [hitProbability, hu, mean_add] at h₁
  have h₂ := mean_indicator_absorb_union_le_hitProbability (a := a) (b := b) hp hp' s t n x
  have h₃ : mean p (absorb (s ∪ t) a) (absorb (s ∪ t) b) (t.indicator fun _ ↦ 1) n x ≤
      F x / M := by
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm]
    exact mul_mean_indicator_absorb_union_le hp hp' hF ht
      (fun y hy ↦ (hD y hy).trans (neg_nonpos.mpr hδ.le)) n x
  linarith

/-- Recurrence in the finite-word sense. If a nonnegative test diverges on
successive outer targets and its negative drift is uniform on each intervening
band, the probabilities of hitting the inner target tend to one. -/
theorem tendsto_hitProbability_one (hp : 0 ≤ p) (hp' : p ≤ 1)
    {s : Set E} {t : ℕ → Set E} {F : E → ℝ} {M δ : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) (hδ : ∀ k, 0 < δ k) (hF : ∀ x, 0 ≤ F x)
    (hst : ∀ k, Disjoint s (t k)) (ht : ∀ k x, x ∈ t k → M k ≤ F x)
    (hD : ∀ k x, x ∉ s ∪ t k → drift p a b F x ≤ -δ k) (x : E)
    (hx : ∀ᶠ k in atTop, x ∉ t k) :
    Tendsto (fun n ↦ hitProbability p a b s n x) atTop (𝓝 1) := by
  by_cases hs : x ∈ s
  · simp [hs]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hlarge : ∀ᶠ k in atTop, max 1 (F x / (ε / 2) + 1) ≤ M k :=
      (tendsto_atTop.mp hM) _
    obtain ⟨k, hk, hxk⟩ := (hlarge.and hx).exists
    have hMk : 0 < M k := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
    have hlt : F x / M k < ε / 2 := by
      have hε' : 0 < ε / 2 := by positivity
      have hlt' : F x / (ε / 2) < M k :=
        (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hk)
      exact (div_lt_iff₀ hMk).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε').mp hlt')
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (F x / ((ε / 2) * δ k)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : max 1 (F x / ((ε / 2) * δ k)) < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast hn)
    have hnpos : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn')
    have hsmall : F x / ((n : ℝ) * δ k) < ε / 2 := by
      apply (div_lt_iff₀ (mul_pos hnpos (hδ k))).mpr
      have hh := (div_lt_iff₀ (mul_pos (by positivity : 0 < ε / 2) (hδ k))).mp
        ((le_max_right _ _).trans_lt hn')
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hh
    have hbound := one_sub_hitProbability_le_of_neg_drift hp hp' (hst k) hMk (hδ k) hF
      (ht k) (hD k) (Nat.cast_pos.mp hnpos) (x := x) (by simp [hs, hxk])
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hitProbability_le_one
      hp hp' s n x))]
    linarith

end TDCSG.Smoothing.RandomTwist
