/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapDensity

/-!
# A common inward suffix for even orders

Use the directions at angles ±π/m. Thirty-one alternating half turns
take both branches inside the replay ball and have slope minus one.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

open Complex
open scoped Real

/-- The odd alternating suffix, starting and ending at the right disk. -/
def sweep (m n : ℕ) : ℕ → Word
  | 0 => [(true, (n / 2 : ℕ))]
  | j + 1 => (true, (n / 2 : ℕ)) :: (false, (m / 2 : ℕ)) :: sweep m n j

private theorem half (hm : 4 ≤ m) (he : Even m) :
    root m ^ ((m / 2 : ℕ) : ℤ) = -1 := by
  rw [zpow_natCast, ← halfPhase_sq, ← pow_mul, mul_comm, Nat.div_mul_cancel he.two_dvd,
    halfPhase_order (by omega)]

private theorem leg (hm : 4 ≤ m) (hn : 4 ≤ n) (he : Even m) (hf : Even n)
    (j : ℕ) (z : ℂ) : point m n (sweep m n j) z = 2 + 4 * j - z := by
  induction j with
  | zero =>
    simp only [sweep, point, rot, order, SpinMask.center, ite_true, rightCenter, half hn hf,
      Nat.cast_zero]
    ring
  | succ j ih =>
    rw [sweep, point, point, ih]
    simp only [rot, order, SpinMask.center, Bool.false_eq_true, ite_false, ite_true,
      leftCenter, rightCenter, half hn hf, half hm he, Nat.cast_succ]
    ring

/-- The common suffix reverses every displacement. -/
theorem sweep_slope (hm : 4 ≤ m) (hn : 4 ≤ n) (he : Even m) (hf : Even n) (j : ℕ) :
    slope m n (sweep m n j) = -1 := by
  have h := point_sub (m := m) (n := n) (sweep m n j) 1 0
  rw [leg hm hn he hf, leg hm hn he hf, sub_zero, sub_zero, mul_one] at h
  rw [slope, ← h]
  ring

private theorem sweep_active (hm : 4 ≤ m) (hn : 4 ≤ n) (he : Even m) (hf : Even n)
    (h : ∀ b : ℝ, 2 ≤ b → b ≤ 62 → ‖x - b‖ ≤ t) {j : ℕ} (hj : j ≤ 15) :
    Active m n t (sweep m n j) (x - 1) := by
  induction j with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp only [point, SpinMask.center, ite_true, rightCenter, dist_eq_norm]
    convert h 2 (by norm_num) (by norm_num) using 2
    push_cast; ring
  | succ j ih =>
    rw [sweep, Active, Active, leg hm hn he hf]
    have hj' : (j : ℝ) ≤ 14 := by exact_mod_cast (show j ≤ 14 by omega)
    refine ⟨⟨ih (by omega), ?_⟩, ?_⟩
    · simp only [SpinMask.center, Bool.false_eq_true, ite_false, leftCenter, dist_eq_norm]
      rw [← norm_neg]
      convert h (4 + 4 * j) (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith) using 2
      push_cast; ring
    · rw [point, leg hm hn he hf]
      simp only [rot, order, SpinMask.center, Bool.false_eq_true, ite_false, ite_true, leftCenter,
        rightCenter, dist_eq_norm, half hm he]
      convert h (6 + 4 * j) (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith) using 2
      push_cast; ring

private theorem bounds (hr : 128 ≤ r) (hx : ‖x‖ = r) (h : 7 * r ≤ 10 * x.re) :
    (∀ b : ℝ, 2 ≤ b → b ≤ 62 → ‖x - b‖ ≤ r - 1) ∧ ‖x - 63‖ < r - 26 := by
  have eq (b : ℝ) : ‖x - b‖ ^ 2 = r ^ 2 + b ^ 2 - 2 * x.re * b := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hx]
    simp [mul_re]; ring
  constructor
  · intro b hb hb'
    have h' : 2 * x.re - b ≥ r - 11 := by linarith
    have h'' : 2 * x.re - b ≥ 0 := by linarith
    nlinarith [eq b, mul_le_mul_of_nonneg_right hb h'']
  · have h' := eq 63
    push_cast at h'
    nlinarith

private theorem admitted (hm : 4 ≤ m) (hn : 4 ≤ n) (he : Even m) (hf : Even n)
    (hr : 128 ≤ r) (hx : ‖x‖ = r) (h : 7 * r ≤ 10 * x.re) :
    ball (x - 1) 1 ⊆ room m n r (sweep m n 15) := by
  obtain ⟨hs, hb⟩ := bounds hr hx h
  have ha := sweep_active hm hn he hf hs (le_refl 15)
  intro y hy
  rw [mem_ball] at hy
  refine ⟨⟨_, by linarith, ha.shift y⟩, ?_⟩
  have ht := dist_triangle (point m n (sweep m n 15) y) (point m n (sweep m n 15) (x - 1)) 0
  rw [point_dist, dist_zero_right, dist_zero_right, leg hm hn he hf _ (x - 1),
    show 2 + 4 * (↑(15 : ℕ) : ℂ) - (x - 1) = -(x - 63) by push_cast; ring,
    norm_neg] at ht
  linarith

private theorem rays (hm : 4 ≤ m) (hr : 128 ≤ r) :
    ∀ v ∈ ({(halfPhase m)⁻¹, halfPhase m} : Set ℂ),
      ‖(r : ℂ) * v‖ = r ∧ 7 * r ≤ 10 * ((r : ℂ) * v).re := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ π / m by positivity) (show π / 4 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm')
  rw [Real.cos_pi_div_four] at hc
  have hc' : 7 ≤ 10 * Real.cos (π / m) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h : halfPhase m = exp (((-(π / m) : ℝ) : ℂ) * I) := by
    unfold halfPhase; congr 1; push_cast; ring
  have hr' : 0 ≤ r := by linarith
  rintro v (rfl | rfl) <;>
    simp only [h, ← exp_neg, ← ofReal_neg, ← neg_mul, neg_neg, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr', norm_exp_ofReal_mul_I, mul_one, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re, Real.cos_neg, true_and] <;>
    nlinarith [mul_le_mul_of_nonneg_left hc' hr']

/-- An explicit common patch at all even orders at least four, including (8,8). -/
theorem even_patch (hm : 4 ≤ m) (hn : 4 ≤ n) (he : Even m) (hf : Even n) (hr : 128 ≤ r) :
    Patch m n r (r - 1 / 2) (1 / 10) (sweep m n 15) (r * (halfPhase m)⁻¹ - 1) := by
  let x := r * (halfPhase m)⁻¹
  let y := r * halfPhase m
  obtain ⟨hx, hx'⟩ := rays hm hr ((halfPhase m)⁻¹) (mem_insert _ _)
  obtain ⟨hy, hy'⟩ := rays hm hr _ (mem_insert_of_mem _ (mem_singleton _))
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · simpa [dist_eq_norm, leftCenter] using hx
  · intro z hz
    have h : dist (x - 1) rightCenter ≤ r - 1 := by
      rw [dist_eq_norm, rightCenter, show x - 1 - 1 = x - (↑(2 : ℝ) : ℂ) by push_cast; ring]
      exact (bounds hr hx hx').1 2 (by norm_num) (by norm_num)
    rw [mem_ball] at hz ⊢
    change dist z (x - 1) < _ at hz
    linarith [dist_triangle z (x - 1) rightCenter]
  intro z hz
  have hz' : z ∈ ball (x - 1) 1 := ball_subset_ball (by norm_num) hz
  refine ⟨admitted hm hn he hf hr hx hx' hz', admitted hm hn he hf hr hy hy' ?_⟩
  have hs : rot m n false 1 (x - 1) = y - 1 := by
    have h : halfPhase m ≠ 0 := exp_ne_zero _
    simp [rot, x, y, SpinMask.center, order, leftCenter, ← halfPhase_sq]
    field_simp
    ring
  rw [mem_ball, ← hs]
  exact (point_dist (m := m) (n := n) [(false, 1)] z (x - 1)).trans_lt hz'

end TDCSG.Physics.SpinWrap
