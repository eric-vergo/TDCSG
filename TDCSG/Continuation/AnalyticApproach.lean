/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticContraction
import TDCSG.Supercritical.DescentAngle

/-!
# Density of translations on the left disk

Take steps of fixed small length directed toward the center. Each step reduces
squared distance until it is within two step lengths. Subtracting the translations
from two such walks gives a translation between arbitrary neighborhoods.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {P : ℂ → Prop} {x y : ℂ}

local notation "L" => leftCenter

theorem one_lt_of_inner_lt (hn : 5 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r) : 1 < r := by
  have h := (necklace_lower hn).1.trans_lt hr
  rw [dist_eq_norm] at h
  apply lt_of_le_of_lt _ h
  simpa only [necklacePoint, leftCenter, sub_re, neg_re, mul_re, ofReal_im, I_re,
    mul_zero, zero_mul, sub_zero, neg_zero, one_re, zero_sub, neg_neg] using
    Complex.re_le_norm (-necklacePoint n - L)

theorem Periods.forward (h : Periods n r P) (hn : n ≠ 0) {s : ℂ} (hs : P s) (k : ℕ) :
    P (Letter.factor n .a ^ k * s) := by
  let u := (Letter.factor n .a)⁻¹
  have hpow (i : ℕ) : P (u ^ i * s) := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ', mul_assoc]; exact h.rotate _ ih
  have hu : u ^ n = 1 := by
    rw [show u = _ from rfl, inv_pow, show Letter.factor n .a ^ n = 1 from
      exp_rotationAngle_pow_self hn, inv_one]
  have hi : u ^ (n - 1) = u⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hu])
  simpa only [pow_mul, hi, u, inv_inv] using hpow ((n - 1) * k)

private theorem Periods.approach (h : Periods n r P) (hn : 3 ≤ n) (hzero : P 0)
    (hx : x ∈ ball L r) {w : ℂ} (hw : P w) (hne : w ≠ 0) :
    ∃ s, P s ∧ x + s ∈ ball L r ∧ dist L (x + s) < 2 * ‖w‖ := by
  have hp := norm_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (dist L x ^ 2 / ‖w‖ ^ 2)
  replace hN := (div_lt_iff₀ (by positivity : 0 < ‖w‖ ^ 2)).mp hN
  induction N generalizing x with
  | zero => norm_num at hN; exact absurd hN (sq_nonneg _).not_gt
  | succ N ih =>
    by_cases hsmall : dist L x < 2 * ‖w‖
    · exact ⟨0, hzero, by simpa, by simpa⟩
    obtain ⟨k, hk⟩ := exists_nearest_power hn (L - x) w
    let v := Letter.factor n .a ^ k * w
    have hdrop : dist L (x + v) ^ 2 + ‖w‖ ^ 2 ≤ dist L x ^ 2 := by
      change ‖L - x - v‖ ^ 2 ≤ _ at hk
      rw [dist_eq_norm] at hsmall
      rw [dist_eq_norm, dist_eq_norm, ← sub_sub]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt hsmall) hp.le]
    have hz : x + v ∈ ball L r := by
      rw [mem_ball, dist_comm] at hx ⊢
      nlinarith [dist_nonneg (x := L) (y := x)]
    obtain ⟨t, ht, ht', hdt⟩ := ih hz (by push_cast at hN; linarith)
    refine ⟨v + t, h.add x v t hx hz ht' (h.forward (by omega) hw k) ht, ?_, ?_⟩
    · rwa [← add_assoc]
    · rwa [← add_assoc]

theorem Periods.approx (h : Periods n r P) (hn : n = 5 ∨ 7 ≤ n)
    (hr : (Real.cos (π / n))⁻¹ < r) (hzero : P 0)
    (hx : x ∈ ball L r) (hy : y ∈ ball L r) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, P s ∧ x + s ∈ ball L r ∧ dist y (x + s) < ε := by
  have hy' := mem_ball.mp hy
  obtain ⟨w, hw, hne, hw'⟩ := h.small hn hr _ (show 0 < min ε (r - dist y L) / 4 by
    exact div_pos (lt_min hε (sub_pos.mpr hy')) (by norm_num))
  obtain ⟨s, hs, hs', hds⟩ := h.approach (by omega) hzero hx hw hne
  obtain ⟨t, ht, _, hdt⟩ := h.approach (by omega) hzero hy hw hne
  have hd : dist y (x + (s + -t)) < min ε (r - dist y L) := by
    rw [← dist_add_right y (x + (s + -t)) t, show x + (s + -t) + t = x + s by ring]
    linarith [dist_triangle (y + t) L (x + s), dist_comm (y + t) L]
  have hz : x + (s + -t) ∈ ball L r := by
    rw [mem_ball]
    linarith [dist_triangle (x + (s + -t)) y L, dist_comm (x + (s + -t)) y, (lt_min_iff.mp hd).2]
  exact ⟨_, h.add x s (-t) hx hs' (by rwa [add_assoc]) hs (h.neg _ ht), hz,
    (lt_min_iff.mp hd).1⟩

theorem hull_approx (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hx : x ∈ ball L r) (hy : y ∈ ball L r) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, HullPeriod n r s ∧ x + s ∈ ball L r ∧ dist y (x + s) < ε := by
  refine (hull_periods (by omega) hr).approx hn hr ?_ hx hy ε hε
  intro z _ _
  exact .strict ⟨r - 1, sub_lt_self _ one_pos, [], by funext t; simp [globalWord], trivial⟩

end TDCSG.Continuation
