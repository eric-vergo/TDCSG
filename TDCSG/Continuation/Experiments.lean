/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment
public import TDCSG.Continuation.Five

/-!
# Strict and closed necklace experiments

At the inner radius the corner is strictly fixed and its closed orbit has
`2 * n - 2` points. At the outer radius the strict orbit has that size.
For `n ≠ 6`, the word `b a` leaves it, and the last letter attains its radius.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical TDCSG.Supercritical.Necklace
open TDCSG.CriticalRadius TDCSG.Letter
open scoped Real ENNReal

namespace TDCSG.Continuation

variable {n : ℕ}

local notation "s" => (Real.cos (π / (n : ℝ)))⁻¹
local notation "R" => necklaceRadius n
local notation "q" => necklacePoint n

private theorem corner_dist (hn : 5 ≤ n) :
    dist q leftCenter = s ∧ dist q rightCenter = s := by
  refine ⟨necklaceLeft_dist hn ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
  have h := necklaceLeft_dist hn (necklacePoint_neg_mem_left hn)
  rwa [leftCenter, dist_neg_neg] at h

private theorem inner_lt_outer (hn : 5 ≤ n) : s < R := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : π / n < π := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < n)]
    nlinarith [Real.pi_pos]
  have hp := Real.sin_pos_of_pos_of_lt_pi (by positivity) ht
  apply Real.lt_sqrt_of_sq_lt
  linarith [sq_pos_of_pos hp]

/-- At the first contact the strict orbit is a singleton, and the closed orbit
is the whole necklace. -/
theorem necklace_inner_comparison (hn : 5 ≤ n) :
    strictOrbit n s q = {q} ∧
    orbit n n s s q = necklaceLeft n ∪ Neg.neg '' necklaceLeft n ∧
    (orbit n n s s q).ncard = 2 * n - 2 := by
  have h := necklace_orbit hn le_rfl (inner_lt_outer hn)
  refine ⟨strictOrbit_outside_openUnion (by omega) ?_, h.1, h.2.1⟩
  simp [openUnion, (corner_dist hn).1, (corner_dist hn).2]

/-- The outer contact is included in the strict necklace interval. -/
theorem necklace_outer_comparison (hn : 5 ≤ n) :
    strictOrbit n R q = necklaceLeft n ∪ Neg.neg '' necklaceLeft n ∧
    (strictOrbit n R q).ncard = 2 * n - 2 ∧ (strictOrbit n R q).Finite := by
  have h := inner_lt_outer hn
  have he : strictOrbit n R q = orbit n n s s q := by
    refine Subset.antisymm ?_ fun _ hx ↦ ⟨_, h, hx⟩
    rintro x ⟨r, hr, hx⟩
    rw [(necklace_orbit hn le_rfl h).1, ← (necklace_orbit hn
      (le_max_right r _) (max_lt hr h)).1]
    exact orbit_mono _ _ (le_max_left _ _) (le_max_left _ _) _ hx
  rw [he]
  exact necklace_orbit hn le_rfl h

private theorem diff_sq (x : ℂ) :
    dist x leftCenter ^ 2 - dist x rightCenter ^ 2 = 4 * x.re := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, leftCenter, rightCenter,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

private theorem turn_coordinates (hn : 5 ≤ n) :
    (b.glob n q).re = 2 * (1 - Real.cos (2 * (π / n))) ∧
    (a.glob n (b.glob n q)).re =
      4 * Real.cos (2 * (π / n)) * (1 - Real.cos (2 * (π / n))) := by
  let t := Complex.exp (-(2 * π * Complex.I / n))
  have ht : t * (q + 1) = 1 - q := by
    have h : -1 + t * (q - -1) = -q := necklacePoint_first hn
    linear_combination h
  have hb : b.glob n q = 2 - q - 2 * t := by
    change 1 + t * (q - 1) = _
    linear_combination ht
  have ha : a.glob n (b.glob n q) = 4 * t - 2 * t ^ 2 - 2 + q := by
    rw [hb]
    change -1 + t * (_ - -1) = _
    linear_combination -ht
  have hq : (q).re = 0 := by
    simp only [necklacePoint, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, zero_mul, sub_zero]
  have et : t = Complex.exp (↑(-(2 * (π / (n : ℝ)))) * Complex.I) := by
    unfold t
    push_cast
    congr 1
    ring
  have ht' : t.re = Real.cos (2 * (π / n)) := by
    rw [et, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have ht₂ : (t ^ 2).re = 2 * Real.cos (2 * (π / n)) ^ 2 - 1 := by
    rw [et, ← Complex.exp_nat_mul, show (↑(2 : ℕ) : ℂ) *
      (↑(-(2 * (π / (n : ℝ)))) * Complex.I) =
      ↑(-(2 * (2 * (π / (n : ℝ))))) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul]
  rw [ha, hb]
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hq, ht', ht₂]
  constructor <;> ring

private theorem contact_dist (hn : 5 ≤ n) : dist (b.glob n q) leftCenter = R := by
  have h := diff_sq (b.glob n q)
  have hr : dist (b.glob n q) rightCenter = s :=
    (Letter.dist_glob n b q).trans (corner_dist hn).2
  rw [hr, (turn_coordinates hn).1, Real.cos_two_mul] at h
  unfold necklaceRadius
  rw [← Real.sqrt_sq (dist_nonneg (x := b.glob n q) (y := leftCenter))]
  congr 1
  linarith [Real.sin_sq_add_cos_sq (π / n)]

private theorem contact_mem (hn : 5 ≤ n) : b.glob n q ∈ strictOrbit n R q :=
  rotation_mem_strictOrbit_of_mem_ball (.inr rfl)
    (mem_ball.mpr ((corner_dist hn).2.trans_lt (inner_lt_outer hn)))

/-- A clockwise left turn at the right polygon's contact point exits the strict
component. Even a word with a different linear part cannot reach this endpoint
strictly. -/
theorem necklace_exit_not_strict (hn : 5 ≤ n) (hne : n ≠ 6) :
    a.glob n (b.glob n q) ∉ strictOrbit n R (b.glob n q) := by
  let x := a.glob n (b.glob n q)
  have hx : dist x leftCenter = R := (Letter.dist_glob n a _).trans (contact_dist hn)
  rw [strictOrbit_eq_of_mem (contact_mem hn), (necklace_outer_comparison hn).1]
  rintro (h | h)
  · exact (inner_lt_outer hn).ne ((necklaceLeft_dist hn h).symm.trans hx)
  have hy : dist x rightCenter = s := by
    obtain ⟨y, hy, he⟩ := h
    change -y = x at he
    rw [← he, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
    exact necklaceLeft_dist hn hy
  have hd := diff_sq x
  rw [hx, hy, (show x.re = _ from (turn_coordinates hn).2)] at hd
  have hd' := diff_sq (b.glob n q)
  rw [contact_dist hn, (show dist (b.glob n q) rightCenter = s from
    (Letter.dist_glob n b q).trans (corner_dist hn).2), (turn_coordinates hn).1] at hd'
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 2 * (π / n) ∈ Icc (0 : ℝ) π := by
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    nlinarith [Real.pi_pos]
  have hc : Real.cos (2 * (π / n)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ha (by positivity)
  have he : Real.cos (2 * (π / n)) = Real.cos (π / 3) := by
    rw [Real.cos_pi_div_three]
    apply mul_right_cancel₀ (sub_pos.mpr hc).ne'
    linarith
  have he' := Real.injOn_cos ha ⟨by positivity, by linarith [Real.pi_pos]⟩ he
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by norm_num)] at he'
  apply hne
  have h : (n : ℝ) = 6 := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith
  exact_mod_cast h

/-- The closed one-letter exit is optimal among all representatives. -/
theorem necklace_exit_radius (hn : 5 ≤ n) (hne : n ≠ 6) :
    dist (b.glob n q) leftCenter = R ∧ Active n R (a.glob n) (b.glob n q) ∧
    radius n (a.glob n) (b.glob n q) = ENNReal.ofReal R := by
  have h : b.glob n q ∈ closedBall a.center R := mem_closedBall.mpr (contact_dist hn).le
  have ha : Active n R (a.glob n) (b.glob n q) := ⟨[a], rfl, h, h, trivial⟩
  have hp := dist_nonneg.trans_lt ((corner_dist hn).1.trans_lt (inner_lt_outer hn))
  refine ⟨contact_dist hn, ha, ha.radius_le.eq_of_not_lt fun hlt ↦ ?_⟩
  exact necklace_exit_not_strict hn hne
    ((mem_strictOrbit_iff_radius_lt (by omega) hp).mpr ⟨_, hlt, rfl⟩)

/-- Turning the other way reaches the outer rim, a singleton strict component.
This exit works even for order six. -/
theorem necklace_inverse_exit (hn : 5 ≤ n) :
    let x := b.glob n q
    let y := aInv.glob n x
    y ∈ orbit n n R R q ∧ strictOrbit n R y = {y} ∧
      y ∉ strictOrbit n R q ∧ radius n (aInv.glob n) x = ENNReal.ofReal R := by
  let x := b.glob n q
  let y := aInv.glob n x
  have hx : dist x leftCenter = R := contact_dist hn
  have hy : dist y leftCenter = R := (Letter.dist_glob n aInv x).trans hx
  have hr : dist x rightCenter = s := (Letter.dist_glob n b q).trans (corner_dist hn).2
  have hs := inner_lt_outer hn
  have hp := dist_nonneg.trans_lt (hr.trans_lt hs)
  have hre : y.re = -x.re := by
    let t := Complex.exp (2 * π * Complex.I / n)
    have ht : t * Complex.exp (-(2 * π * Complex.I / n)) = 1 := by
      unfold t
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have he : y = q + 2 * t - 2 := by
      change -1 + t * ((1 + Complex.exp (-(2 * π * Complex.I / n)) * (q - 1)) - -1) = _
      linear_combination (q - 1) * ht
    have hq : (q).re = 0 := by
      simp only [necklacePoint, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        mul_zero, zero_mul, sub_zero]
    have ht' : t.re = Real.cos (2 * (π / n)) := by
      rw [← Complex.exp_ofReal_mul_I_re]
      unfold t
      push_cast
      congr 2
      ring
    rw [he, show x.re = _ from (turn_coordinates hn).1]
    simp [Complex.mul_re, hq, ht']
    ring
  have hfar : R < dist y rightCenter := by
    have h := diff_sq y
    have h' := diff_sq x
    rw [hy, hre] at h
    rw [hx, hr] at h'
    nlinarith [show 0 ≤ s from hr ▸ dist_nonneg, dist_nonneg (x := y) (y := rightCenter)]
  have hsingle : strictOrbit n R y = {y} := by
    apply strictOrbit_outside_openUnion (by omega)
    rintro (h | h)
    · exact hy.not_lt (mem_ball.mp h)
    · exact hfar.not_gt (mem_ball.mp h)
  have hne : y ∉ strictOrbit n R q := by
    intro h
    have hm := contact_mem hn
    rw [← strictOrbit_eq_of_mem h, hsingle, mem_singleton_iff] at hm
    change x = y at hm
    exact (hr.trans_lt hs).not_ge (hm ▸ hfar.le : R ≤ dist x rightCenter)
  have hm : x ∈ closedBall aInv.center R := mem_closedBall.mpr hx.le
  have ha : Active n R (aInv.glob n) x := ⟨[aInv], rfl, hm, hm, trivial⟩
  have ho : x ∈ orbit n n R R q := strictOrbit_subset_orbit _ _ _ (contact_mem hn)
  refine ⟨(orbit_eq_of_mem ho).subset ha.mem_orbit, hsingle, hne,
    ha.radius_le.eq_of_not_lt fun hlt ↦ hne ?_⟩
  rw [← strictOrbit_eq_of_mem (contact_mem hn)]
  exact (mem_strictOrbit_iff_radius_lt (by omega) hp).mpr ⟨_, hlt, rfl⟩

end TDCSG.Continuation
