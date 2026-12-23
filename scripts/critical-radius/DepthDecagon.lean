/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG.CriticalRadius.Five.Cyclotomic
import Mathlib.Tactic.Linarith

/-!
# Exact interval checks for the fivefold depth decagon

Run this script with `lake env lean scripts/critical-radius/DepthDecagon.lean`.
The root enclosures are proved over the reals. The four endpoint traces
are checked by exact rational interval arithmetic.
-/

open TDCSG.Five
open scoped goldenRatio

private theorem tau_bounds : (0.6180339887 : ℝ) ≤ φ - 1 ∧ φ - 1 ≤ 0.6180339888 := by
  have hlo : (2.2360679774 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 5 ≤ (2.2360679776 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem im_bounds {z : ℂ} {lo hi ilo ihi : ℝ}
    (hz : ‖z‖ = 1) (hiz : 0 ≤ z.im) (hre : lo ≤ |z.re| ∧ |z.re| ≤ hi)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hilo : 0 ≤ ilo) (hihi : 0 ≤ ihi)
    (hl : ilo ^ 2 + hi ^ 2 ≤ 1) (hh : 1 ≤ ihi ^ 2 + lo ^ 2) :
    ilo ≤ z.im ∧ z.im ≤ ihi := by
  have hn : |z.re| ^ 2 + z.im ^ 2 = 1 := by
    rw [sq_abs, pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have h₁ := (sq_le_sq₀ hlo (abs_nonneg _)).mpr hre.1
  have h₂ := (sq_le_sq₀ (abs_nonneg _) hhi).mpr hre.2
  exact ⟨(sq_le_sq₀ hilo hiz).mp (by linarith), (sq_le_sq₀ hiz hihi).mp (by linarith)⟩

private theorem zeta_bounds :
    (0.309016 : ℝ) ≤ zeta.re ∧ zeta.re ≤ 0.309018 ∧
      (0.951056 : ℝ) ≤ zeta.im ∧ zeta.im ≤ 0.951058 := by
  have hre : (0.309016 : ℝ) ≤ zeta.re ∧ zeta.re ≤ 0.309018 := by
    rw [re_zeta]
    constructor <;> linarith [tau_bounds.1, tau_bounds.2]
  have him : 0 ≤ zeta.im := by
    rw [zeta, show 2 * (Real.pi : ℂ) * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by
      push_cast
      ring, Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  exact ⟨hre.1, hre.2, im_bounds norm_zeta him
    (by rwa [abs_of_nonneg (by linarith [hre.1])]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem zeta_sq_bounds :
    (-0.809018 : ℝ) ≤ (zeta ^ 2).re ∧ (zeta ^ 2).re ≤ -0.809016 ∧
      (0.587784 : ℝ) ≤ (zeta ^ 2).im ∧ (zeta ^ 2).im ≤ 0.587786 := by
  have hre : (-0.809018 : ℝ) ≤ (zeta ^ 2).re ∧ (zeta ^ 2).re ≤ -0.809016 := by
    rw [re_zeta_sq]
    constructor <;> linarith [tau_bounds.1, tau_bounds.2]
  have hre' : (0.80901699 : ℝ) ≤ |(zeta ^ 2).re| ∧ |(zeta ^ 2).re| ≤ 0.809017 := by
    rw [abs_of_nonpos (by linarith [hre.2]), re_zeta_sq]
    constructor <;> linarith [tau_bounds.1, tau_bounds.2]
  have him : 0 ≤ (zeta ^ 2).im := by
    rw [pow_two, Complex.mul_im]
    nlinarith [mul_nonneg (show 0 ≤ zeta.re by linarith [zeta_bounds.1])
      (show 0 ≤ zeta.im by linarith [zeta_bounds.2.2.1])]
  exact ⟨hre.1, hre.2, im_bounds (by rw [norm_pow, norm_zeta, one_pow]) him hre'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private structure Interval where
  lo : ℚ
  hi : ℚ

private def Interval.point (x : ℚ) : Interval := ⟨x, x⟩

private def Interval.neg (x : Interval) : Interval := ⟨-x.hi, -x.lo⟩

private def Interval.add (x y : Interval) : Interval := ⟨x.lo + y.lo, x.hi + y.hi⟩

private def Interval.mul (x y : Interval) : Interval :=
  ⟨min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
    max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi))⟩

private abbrev Box := Interval × Interval

private def add (x y : Box) : Box := (x.1.add y.1, x.2.add y.2)

private def sub (x y : Box) : Box := (x.1.add y.1.neg, x.2.add y.2.neg)

private def scale (s : Interval) (x : Box) : Box := (s.mul x.1, s.mul x.2)

private def normSqUpper (x : Box) : ℚ :=
  max (x.1.lo ^ 2) (x.1.hi ^ 2) + max (x.2.lo ^ 2) (x.2.hi ^ 2)

private inductive Slope
  | minusOne | zero | one | two

private def rootBox : Slope → Box
  | .minusOne => (⟨0.309016, 0.309018⟩, ⟨-0.951058, -0.951056⟩)
  | .zero => (Interval.point 1, Interval.point 0)
  | .one => (⟨0.309016, 0.309018⟩, ⟨0.951056, 0.951058⟩)
  | .two => (⟨-0.809018, -0.809016⟩, ⟨0.587784, 0.587786⟩)

private def testBounds (k : ℕ) (s : Interval) : List ℚ := Id.run do
  let word : List (Slope × ℚ) := (List.replicate k [(.minusOne, -1), (.zero, 1)]).flatten ++
    [(.one, -1)] ++ (List.replicate k [(.two, 1), (.one, -1)]).flatten ++ [(.zero, 1)]
  let w : Box := (Interval.point (-1.44), Interval.point (-1.77))
  let mut u := Slope.zero
  let mut p := scale s (sub (rootBox .zero) (rootBox .one))
  let mut bounds := []
  for (v, c) in word do
    let b := add p (scale (Interval.point c) (rootBox u))
    bounds := normSqUpper (sub b w) :: bounds
    p := sub b (scale (Interval.point c) (rootBox v))
    u := v
  return bounds.reverse

private def tauBox : Interval := ⟨0.618033, 0.618035⟩

private def splitBox : Interval := (Interval.point 2).add (((Interval.point 3).mul tauBox).neg)

private def scenarios : List (ℕ × Interval × ℚ) := [
  (2, tauBox.neg, 9.661), (2, splitBox, 9.665), (1, splitBox, 9.612), (1, tauBox, 9.116)]

private def certificate : Bool :=
  scenarios.all fun (k, s, bound) =>
    let tests := testBounds k s
    tests.length == 4 * k + 2 && tests.all fun a => decide (a < bound ∧ a < (3.11 : ℚ) ^ 2)

example : certificate = true := by decide +kernel

example : (0.44 : ℚ) ^ 2 + (1.77 : ℚ) ^ 2 < 2 ^ 2 ∧ (3.11 : ℚ) + 0.01 < 25 / 8 := by norm_num

example : ‖(2 : ℂ) * zeta ^ 4 - 3‖ ^ 2 = 16 - 3 * Real.sqrt 5 := by
  have hn : ‖zeta ^ 4‖ ^ 2 = 1 := by rw [norm_pow, norm_zeta, one_pow, one_pow]
  calc
    ‖(2 : ℂ) * zeta ^ 4 - 3‖ ^ 2 = 13 - 12 * (zeta ^ 4).re := by
      rw [Complex.sq_norm, Complex.normSq_apply] at hn ⊢
      simp [Complex.mul_re, Complex.mul_im]
      nlinarith
    _ = _ := by rw [re_zeta_pow_four]; unfold Real.goldenRatio; ring

-- Upper bounds for the four maxima, rounded up to nine decimal places.
#eval scenarios.map fun (k, s, _) =>
  let bounds := testBounds k s
  (bounds.length, ((bounds.foldl max 0) * 10 ^ 9).ceil)
