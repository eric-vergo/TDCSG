/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import TDCSG.CriticalRadius.ChordReach

/-!
# Uniform approximation by two golden steps

Two exact step lengths in ratio φ suffice on an interval of length at least
their sum. Each shorter step is a difference of its two predecessors. One of
the two orders keeps the intermediate point inside the same closed interval.
Greedy refinement uses at most one such step at each scale.
-/

public section

open scoped goldenRatio
open TDCSG.CriticalRadius

namespace TDCSG.Five.GoldenCost

variable {ρ a t x y z B C : ℝ}

private def Moves (ρ x y B : ℝ) : Prop :=
  ∃ w : List Letter, (w.length : ℝ) ≤ B ∧
    ∀ r ≥ ρ, applyWord 5 r w x = (y : ℂ)

private theorem Moves.append (h : Moves ρ x y B) (k : Moves ρ y z C) : Moves ρ x z (B + C) := by
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨v, hv, hv'⟩ := k
  refine ⟨u ++ v, ?_, fun r hr ↦ ?_⟩
  · rw [List.length_append, Nat.cast_add]
    exact add_le_add hu hv
  · rw [applyWord_append, hu' r hr, hv' r hr]

private theorem Moves.mono (h : Moves ρ x y B) (hBC : B ≤ C) : Moves ρ x y C := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw.trans hBC, he⟩

private theorem intermediate {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ha : s + u ≤ 2 * a)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (hd : |y - x| = s - u) :
    ∃ z : ℝ, |z| ≤ a ∧
      (|z - x| = s ∧ |y - z| = u ∨ |z - x| = u ∧ |y - z| = s) := by
  have aux {p q : ℝ} (hp : |p| ≤ a) (he : q - p = s - u) :
      ∃ z : ℝ, |z| ≤ a ∧
        (|z - p| = s ∧ |q - z| = u ∨ |z - p| = u ∧ |q - z| = s) := by
    rw [abs_le] at hp
    by_cases h : p + s ≤ a
    · refine ⟨p + s, abs_le.mpr ⟨by linarith, h⟩, .inl ⟨?_, ?_⟩⟩
      · rw [add_sub_cancel_left, abs_of_nonneg hs]
      · rw [show q - (p + s) = -u by linarith, abs_neg, abs_of_nonneg hu]
    · refine ⟨p - u, abs_le.mpr ⟨by linarith, by linarith⟩, .inr ⟨?_, ?_⟩⟩
      · rw [show p - u - p = -u by ring, abs_neg, abs_of_nonneg hu]
      · rw [show q - (p - u) = s by linarith, abs_of_nonneg hs]
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact aux hx hd
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hd
    obtain ⟨z, hz, hz'⟩ := aux hy hd
    refine ⟨z, hz, ?_⟩
    rw [abs_sub_comm z x, abs_sub_comm y z]
    exact hz'.elim (fun h ↦ .inr h.symm) (fun h ↦ .inl h.symm)

private def Steps (ρ a t B : ℝ) : Prop :=
  ∀ x y : ℝ, |x| ≤ a → |y| ≤ a → |y - x| = t → Moves ρ x y B

private theorem Steps.sub {s u : ℝ} (h : Steps ρ a s B) (k : Steps ρ a u C)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (ha : s + u ≤ 2 * a) : Steps ρ a (s - u) (B + C) := by
  intro x y hx hy hd
  obtain ⟨z, hz, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := intermediate hs hu ha hx hy hd
  · exact (h x z hx hz h₁).append (k z y hz hy h₂)
  · rw [add_comm]
    exact (k x z hx hz h₁).append (h z y hz hy h₂)

private theorem scales (ht : 0 < t) (ha : t + t / φ ≤ 2 * a) (hB : 0 < B)
    (h : Steps ρ a t B) (k : Steps ρ a (t / φ) B) (n : ℕ) :
    Steps ρ a (t / φ ^ n) (B * φ ^ n) := by
  have hp := Real.goldenRatio_pos
  have hφ := Real.one_lt_goldenRatio.le
  induction n using Nat.twoStepInduction with
  | zero => simpa
  | one =>
    rw [pow_one]
    exact fun x y hx hy hd ↦ (k x y hx hy hd).mono (le_mul_of_one_le_right hB.le hφ)
  | more n ih jh =>
    have hd : t / φ ^ (n + 2) = t / φ ^ n - t / φ ^ (n + 1) := by
      rw [pow_add, pow_succ φ n, ← div_div, ← div_div, div_eq_mul_inv _ (φ ^ 2),
        div_eq_mul_inv _ φ, ← inv_pow, Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
      ring
    have he : B * φ ^ (n + 2) = B * φ ^ n + B * φ ^ (n + 1) := by
      linear_combination B * Real.goldenRatio_pow_sub_goldenRatio_pow n
    rw [hd, he]
    refine ih.sub jh (by positivity) (by positivity) (le_trans ?_ ha)
    exact add_le_add (div_le_self ht.le (one_le_pow₀ hφ))
      (div_le_div_of_nonneg_left ht.le hp (le_self_pow₀ hφ (by omega)))

private theorem refine_once (hs : Steps ρ a t B) (ht : 0 < t) (hB : 0 ≤ B)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (hd : |y - x| ≤ 2 * t) :
    ∃ z : ℝ, |z| ≤ a ∧ |y - z| ≤ t ∧ Moves ρ x z B := by
  by_cases h : |y - x| ≤ t
  · exact ⟨x, hx, h, [], by simpa, fun _ _ ↦ rfl⟩
  rw [abs_le] at hd
  rw [abs_le] at hx hy
  rcases lt_or_ge (y - x) 0 with h' | h'
  · rw [abs_of_neg h'] at h
    have hz : |x - t| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨x - t, hz, abs_le.mpr ⟨by linarith, by linarith⟩,
      hs _ _ (abs_le.mpr hx) hz ?_⟩
    rw [show x - t - x = -t by ring, abs_neg, abs_of_pos ht]
  · rw [abs_of_nonneg h'] at h
    have hz : |x + t| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨x + t, hz, abs_le.mpr ⟨by linarith, by linarith⟩,
      hs _ _ (abs_le.mpr hx) hz ?_⟩
    rw [add_sub_cancel_left, abs_of_pos ht]


private theorem greedy (ht : 0 < t) (ha : t + t / φ = 2 * a) (hB : 0 < B)
    (h : Steps ρ a t B) (k : Steps ρ a (t / φ) B)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (n : ℕ) :
    ∃ z : ℝ, |z| ≤ a ∧ |y - z| ≤ t / φ ^ n ∧ Moves ρ x z (B * φ ^ (n + 2)) := by
  have hp := Real.goldenRatio_pos
  have hφ := Real.one_lt_goldenRatio.le
  induction n with
  | zero =>
    have hd : |y - x| ≤ 2 * t := by
      have hle := div_le_self ht.le hφ
      linarith [abs_sub y x]
    obtain ⟨z, hz, he, hw⟩ := refine_once h ht hB.le hx hy hd
    rw [pow_zero, div_one]
    exact ⟨z, hz, he, hw.mono (le_mul_of_one_le_right hB.le (one_le_pow₀ hφ))⟩
  | succ n ih =>
    obtain ⟨z, hz, he, hw⟩ := ih
    have hd : |y - z| ≤ 2 * (t / φ ^ (n + 1)) := by
      rw [pow_succ, ← div_div]
      refine he.trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm 2]
      exact mul_le_mul_of_nonneg_left Real.goldenRatio_lt_two.le (by positivity)
    obtain ⟨u, hu, hu', hv⟩ := refine_once (scales ht ha.le hB h k (n + 1))
      (by positivity) (by positivity) hz hy hd
    refine ⟨u, hu, hu', (hw.append hv).mono ?_⟩
    exact le_of_eq (by linear_combination -B * Real.goldenRatio_pow_sub_goldenRatio_pow (n + 1))

/-- On an interval whose length is the sum of two golden step sizes, two
bounded-cost steps yield a uniform inverse-tolerance bound for all pairs. -/
theorem interval (ht : 0 < t) (ha : t + t / φ = 2 * a) (hB : 0 < B)
    (seed : ∀ x d : ℝ, |x| ≤ a → |x + d| ≤ a → (|d| = t ∨ |d| = t / φ) →
      ∃ w : List Letter, (w.length : ℝ) ≤ B ∧ ∀ r ≥ ρ, applyWord 5 r w x = ((x + d : ℝ) : ℂ))
    (hx : |x| ≤ a) (hy : |y| ≤ a) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ t) :
    ∃ w : List Letter, ε * w.length ≤ B * t * φ ^ 3 ∧
      ∀ r ≥ ρ, dist (applyWord 5 r w x) (y : ℂ) < ε := by
  have hp := Real.goldenRatio_pos
  have H (u : ℝ) (hu : u = t ∨ u = t / φ) : Steps ρ a u B := by
    intro p q hp hq hd
    have h := seed p (q - p) hp (by rwa [add_sub_cancel]) (by rwa [hd])
    rw [add_sub_cancel] at h
    exact h
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hε).mpr hs) Real.one_lt_goldenRatio
  obtain ⟨z, -, hz, w, hw, he⟩ := greedy ht ha hB (H t (.inl rfl)) (H _ (.inr rfl)) hx hy (n + 1)
  refine ⟨w, ?_, fun r hr ↦ ?_⟩
  · calc
      ε * w.length ≤ ε * (B * φ ^ (n + 1 + 2)) := by gcongr
      _ = B * (φ ^ n * ε) * φ ^ 3 := by ring
      _ ≤ _ := by
        have := (le_div_iff₀ hε).mp hn
        gcongr
  · rw [he r hr, dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hz.trans_lt ((div_lt_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn'))

end TDCSG.Five.GoldenCost
