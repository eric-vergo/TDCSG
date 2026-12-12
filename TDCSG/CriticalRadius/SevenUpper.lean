/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
public import TDCSG.CriticalRadius.SplitExamples
public import TDCSG.CriticalRadius.ThreeReflections

/-!
# An infinite order-seven orbit at the candidate radius

A four-word folded-return certificate constructs an infinite orbit at the candidate radius.
-/

open Complex Set
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius
open CriticalRadius.ThreeReflections (FourStep region)

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

/-- Coefficients in the seven powers of the seventh root of unity. -/
structure Coeffs where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  deriving DecidableEq

namespace Coeffs

instance : Zero Coeffs := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add Coeffs := ⟨fun x y ↦ ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2,
  x.a3 + y.a3, x.a4 + y.a4, x.a5 + y.a5, x.a6 + y.a6⟩⟩

instance : Sub Coeffs := ⟨fun x y ↦ ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2,
  x.a3 - y.a3, x.a4 - y.a4, x.a5 - y.a5, x.a6 - y.a6⟩⟩

instance : SMul ℤ Coeffs := ⟨fun k x ↦ ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3,
  k * x.a4, k * x.a5, k * x.a6⟩⟩

/-- Evaluation before dividing by the common denominator of the certificate points. -/
noncomputable def value (x : Coeffs) : ℂ :=
  x.a0 + x.a1 * ζ + x.a2 * ζ ^ 2 + x.a3 * ζ ^ 3 +
    x.a4 * ζ ^ 4 + x.a5 * ζ ^ 5 + x.a6 * ζ ^ 6

/-- The point encoded by a row of certificate coefficients. -/
noncomputable def point (x : Coeffs) : ℂ := x.value / 16

theorem value_add (x y : Coeffs) : (x + y).value = x.value + y.value := by
  simp only [value, show x + y = Coeffs.mk _ _ _ _ _ _ _ from rfl]
  push_cast
  ring

theorem value_sub (x y : Coeffs) : (x - y).value = x.value - y.value := by
  simp only [value, show x - y = Coeffs.mk _ _ _ _ _ _ _ from rfl]
  push_cast
  ring

theorem value_smul (k : ℤ) (x : Coeffs) : (k • x).value = (k : ℂ) * x.value := by
  simp only [value, show k • x = Coeffs.mk _ _ _ _ _ _ _ from rfl]
  push_cast
  ring

@[simp] theorem point_zero : (0 : Coeffs).point = 0 := by
  change (⟨0, 0, 0, 0, 0, 0, 0⟩ : Coeffs).point = 0
  norm_num [point, value]

@[simp] theorem point_add (x y : Coeffs) : (x + y).point = x.point + y.point := by
  simp only [point, value_add, add_div]

@[simp] theorem point_sub (x y : Coeffs) : (x - y).point = x.point - y.point := by
  simp only [point, value_sub, sub_div]

/-- Move the coefficients one place forward around the cycle. -/
def rotate (x : Coeffs) : Coeffs := ⟨x.a6, x.a0, x.a1, x.a2, x.a3, x.a4, x.a5⟩

theorem value_rotate (x : Coeffs) : x.rotate.value = ζ * x.value := by
  have h := FoldedWalk.zeta_pow_order (n := 7) (by decide)
  simp only [value, rotate]
  linear_combination -(x.a6 : ℂ) * h

/-- Move the coefficients forward by the given number of powers. -/
def rotateBy : ℕ → Coeffs → Coeffs
  | 0, x => x
  | k + 1, x => (rotateBy k x).rotate

theorem value_rotateBy (k : ℕ) (x : Coeffs) : (rotateBy k x).value = ζ ^ k * x.value := by
  induction k with
  | zero => simp [rotateBy]
  | succ k ih => rw [rotateBy, value_rotate, ih, pow_succ', mul_assoc]

theorem point_rotateBy (k : ℕ) (x : Coeffs) : (rotateBy k x).point = ζ ^ k * x.point := by
  rw [point, value_rotateBy, point, mul_div_assoc]

/-- Cyclic convolution of the two coefficient vectors. -/
def mul (x y : Coeffs) : Coeffs :=
  x.a0 • y + x.a1 • y.rotate + x.a2 • y.rotate.rotate + x.a3 • (y.rotateBy 3) +
    x.a4 • (y.rotateBy 4) + x.a5 • (y.rotateBy 5) + x.a6 • (y.rotateBy 6)

theorem value_mul (x y : Coeffs) : (x.mul y).value = x.value * y.value := by
  rw [mul]
  simp only [value_add, value_smul, value_rotate, value_rotateBy]
  conv_rhs => rw [value]
  ring

private theorem zeta_exp : ζ = exp ((↑(2 * π / 7 : ℝ) : ℂ) * I) := by
  rw [FoldedWalk.zeta_eq_exp]
  congr 1
  push_cast
  ring

private theorem zeta_im_pos : 0 < (ζ).im := by
  rw [zeta_exp, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- The real part of the first seventh root of unity is half the real generator. -/
public theorem zeta_re : (ζ).re = θ / 2 := by
  rw [zeta_exp, exp_ofReal_mul_I_re]
  ring

/-- The sixth power of the first seventh root of unity is its conjugate. -/
public theorem conj_zeta : conj ζ = ζ ^ 6 := by
  have hm : ζ * conj ζ = 1 := by
    rw [mul_conj', FoldedWalk.zeta, Letter.norm_factor]
    norm_num
  have hp := FoldedWalk.zeta_pow_order (n := 7) (by decide)
  apply mul_left_cancel₀ (show ζ ≠ 0 from fun h ↦ by simp [h] at hm)
  rwa [← pow_succ', hp]

private theorem zeta_sq : ζ ^ 2 = (θ : ℂ) * ζ - 1 := by
  have hs : ζ + conj ζ = (θ : ℂ) := by
    rw [add_conj, zeta_re]
    push_cast
    ring
  have hm : ζ * conj ζ = 1 := by
    rw [mul_conj', FoldedWalk.zeta, Letter.norm_factor]
    norm_num
  linear_combination ζ * hs - hm

private theorem zeta_cube : ζ ^ 3 = ((θ : ℂ) ^ 2 - 1) * ζ - θ := by
  linear_combination (ζ + (θ : ℂ)) * zeta_sq

private theorem conj_zeta_sq : conj (ζ ^ 2) = ζ ^ 5 := by
  rw [map_pow, conj_zeta, ← pow_mul]
  norm_num
  have hp := FoldedWalk.zeta_pow_order (n := 7) (by decide)
  calc
    ζ ^ 12 = ζ ^ 7 * ζ ^ 5 := pow_add ζ 7 5
    _ = ζ ^ 5 := by rw [hp, one_mul]

private theorem conj_zeta_cube : conj (ζ ^ 3) = ζ ^ 4 := by
  rw [map_pow, conj_zeta, ← pow_mul]
  norm_num
  have hp := FoldedWalk.zeta_pow_order (n := 7) (by decide)
  calc
    ζ ^ 18 = (ζ ^ 7) ^ 2 * ζ ^ 4 := by rw [← pow_mul, ← pow_add]
    _ = ζ ^ 4 := by rw [hp, one_pow, one_mul]

/-- Reverse the nonconstant coefficients to conjugate the value. -/
def star (x : Coeffs) : Coeffs := ⟨x.a0, x.a6, x.a5, x.a4, x.a3, x.a2, x.a1⟩

theorem value_star (x : Coeffs) : x.star.value = conj x.value := by
  have h4 := congrArg conj conj_zeta_cube
  have h5 := congrArg conj conj_zeta_sq
  have h6 := congrArg conj conj_zeta
  simp only [conj_conj] at h4 h5 h6
  simp only [value, star, map_add, map_mul, map_intCast,
    conj_zeta, conj_zeta_sq, conj_zeta_cube, ← h4, ← h5, ← h6]
  ring

theorem point_star (x : Coeffs) : x.star.point = conj x.point := by
  rw [point, value_star]
  simp [point, map_ofNat]

/-- Remove the common coefficient using the sum of the seventh roots. -/
def normalize (x : Coeffs) : Coeffs :=
  x - x.a6 • ⟨1, 1, 1, 1, 1, 1, 1⟩

private theorem sum_zeta : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
    linear_combination FoldedWalk.zeta_pow_order (n := 7) (by decide)
  have hn : ζ ≠ 1 := by
    intro he
    have hi := zeta_im_pos
    simp [he] at hi
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

theorem value_normalize (x : Coeffs) : x.normalize.value = x.value := by
  rw [normalize, value_sub, value_smul]
  norm_num [value, sum_zeta]

theorem point_normalize (x : Coeffs) : x.normalize.point = x.point := by
  rw [point, value_normalize, point]

private theorem re_zeta_sq : (ζ ^ 2).re = (θ ^ 2 - 2) / 2 := by
  rw [zeta_sq]
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zeta_re, one_re]
  ring

private theorem re_zeta_cube : (ζ ^ 3).re = (1 - θ - θ ^ 2) / 2 := by
  rw [zeta_cube]
  simp only [← ofReal_pow, ← ofReal_one, ← ofReal_sub, sub_re, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, zeta_re]
  linear_combination (1 / 2 : ℝ) * theta_polynomial

private theorem im_zeta_sq : (ζ ^ 2).im = θ * (ζ).im := by
  rw [zeta_sq, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, one_im, sub_zero]

private theorem im_zeta_cube : (ζ ^ 3).im = (θ ^ 2 - 1) * (ζ).im := by
  rw [zeta_cube, ← ofReal_pow, ← ofReal_one, ← ofReal_sub]
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]

/-- A quadratic in twice the cosine of the seventh-root angle. -/
structure Quadratic where
  a : ℤ
  b : ℤ
  c : ℤ

noncomputable def Quadratic.value (q : Quadratic) : ℝ := q.a + q.b * θ + q.c * θ ^ 2

/-- Twice the real part of the evaluated coefficient vector. -/
def twiceReal (x : Coeffs) : Quadratic :=
  let s1 := x.a1 + x.a6
  let s2 := x.a2 + x.a5
  let s3 := x.a3 + x.a4
  ⟨2 * x.a0 - 2 * s2 + s3, s1 - s3, s2 - s3⟩

/-- The imaginary part of the evaluated vector divided by the sine of the root angle. -/
def imag (x : Coeffs) : Quadratic :=
  let d3 := x.a3 - x.a4
  ⟨x.a1 - x.a6 - d3, x.a2 - x.a5, d3⟩

theorem twiceReal_value (x : Coeffs) : x.twiceReal.value = 2 * x.value.re := by
  simp only [twiceReal, Quadratic.value, value, add_re, intCast_re, mul_re, intCast_im,
    zero_mul, sub_zero, ← conj_zeta_cube, ← conj_zeta_sq, ← conj_zeta, conj_re,
    zeta_re, re_zeta_sq, re_zeta_cube]
  push_cast
  ring

theorem imag_value (x : Coeffs) : x.imag.value * (ζ).im = x.value.im := by
  simp only [imag, Quadratic.value, value, add_im, intCast_im, mul_im, intCast_re,
    zero_mul, add_zero, ← conj_zeta_cube, ← conj_zeta_sq, ← conj_zeta, conj_im,
    im_zeta_sq, im_zeta_cube]
  push_cast
  ring

/-- The lower endpoint for isolating the cosine, with denominator `boundDen`. -/
def boundNum : ℤ := 1246979603717467

/-- The common denominator of the root interval. -/
def boundDen : ℤ := 1000000000000000

local notation "lo" => ((boundNum : ℝ) / (boundDen : ℝ))
local notation "hi" => (((boundNum : ℝ) + 1) / (boundDen : ℝ))

private theorem theta_interval : lo < θ ∧ θ < hi := by
  have hθ : 1 < θ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π / 7) (y := π / 3)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h
    linarith only [h]
  let g (x : ℝ) := x ^ 3 + x ^ 2 - 2 * x - 1
  have hg : Continuous g := by fun_prop
  obtain ⟨x, hx, hxg⟩ := intermediate_value_Ioo (a := lo) (b := hi)
    (by norm_num [boundNum, boundDen]) hg.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from
      ⟨by norm_num [g, boundNum, boundDen], by norm_num [g, boundNum, boundDen]⟩)
  have hx₁ : 1 < x := lt_trans (by norm_num [boundNum, boundDen]) hx.1
  have hdiff : (x - θ) * (x ^ 2 + x * θ + θ ^ 2 + x + θ - 2) = 0 := by
    dsimp only [g] at hxg
    linear_combination hxg - theta_polynomial
  have hpos : 0 < x ^ 2 + x * θ + θ ^ 2 + x + θ - 2 := by
    have hmul : 0 ≤ x * θ :=
      mul_nonneg (zero_le_one.trans hx₁.le) (zero_le_one.trans hθ.le)
    linarith only [hx₁, hθ, hmul, sq_nonneg x, sq_nonneg (θ : ℝ)]
  rwa [← sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')]

/-- Rational bounds for twice the cosine of the first seventh-root angle. -/
public theorem theta_bounds : 1.246979603717467 < θ ∧ θ < 1.246979603717468 := by
  convert theta_interval using 2 <;> norm_num [boundNum, boundDen]

/-- The lower bound for a quadratic on the isolating interval times its denominator squared. -/
def Quadratic.lower (q : Quadratic) : ℤ :=
  q.a * boundDen ^ 2 +
    min (q.b * boundNum) (q.b * (boundNum + 1)) * boundDen +
    min (q.c * boundNum ^ 2) (q.c * (boundNum + 1) ^ 2)

private theorem min_mul_le (a l x r : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    min (a * l) (a * r) ≤ a * x := by
  rcases le_or_gt 0 a with ha | ha
  · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hl ha)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hr ha.le)

theorem Quadratic.lower_le (q : Quadratic) :
    (q.lower : ℝ) ≤ q.value * (boundDen : ℝ) ^ 2 := by
  have hd : 0 < (boundDen : ℝ) := by norm_num [boundDen]
  have hlo : 0 ≤ lo := by norm_num [boundDen, boundNum]
  have hhi : 0 ≤ hi := by norm_num [boundDen, boundNum]
  have hθ := theta_interval
  have hθ_sq : lo ^ 2 ≤ θ ^ 2 ∧ θ ^ 2 ≤ hi ^ 2 :=
    ⟨pow_le_pow_left₀ hlo hθ.1.le 2, pow_le_pow_left₀ (hlo.trans hθ.1.le) hθ.2.le 2⟩
  have hlin := min_mul_le q.b ((boundNum : ℝ)) (θ * (boundDen : ℝ))
    ((boundNum : ℝ) + 1) ((div_le_iff₀ hd).mp hθ.1.le) ((le_div_iff₀ hd).mp hθ.2.le)
  have hsquare : min ((q.c : ℝ) * (boundNum : ℝ) ^ 2)
      ((q.c : ℝ) * ((boundNum : ℝ) + 1) ^ 2) ≤
      (q.c : ℝ) * (θ ^ 2 * (boundDen : ℝ) ^ 2) := by
    apply min_mul_le
    · exact (div_le_iff₀ (sq_pos_of_pos hd)).mp (by simpa only [div_pow] using hθ_sq.1)
    · exact (le_div_iff₀ (sq_pos_of_pos hd)).mp (by simpa only [div_pow] using hθ_sq.2)
  simp only [Quadratic.lower, Quadratic.value]
  push_cast
  have ht := mul_le_mul_of_nonneg_right hlin hd.le
  linarith only [ht, hsquare]

theorem Quadratic.nonneg {q : Quadratic} (h : 0 ≤ q.lower) : 0 ≤ q.value := by
  have h' : 0 ≤ (q.lower : ℝ) := by exact_mod_cast h
  exact nonneg_of_mul_nonneg_left (h'.trans q.lower_le)
    (by norm_num [boundDen])

theorem Quadratic.pos {q : Quadratic} (h : 0 < q.lower) : 0 < q.value := by
  have h' : 0 < (q.lower : ℝ) := by exact_mod_cast h
  exact pos_of_mul_pos_left (h'.trans_le q.lower_le)
    (by norm_num [boundDen])

/-- The quadratic whose sign tests membership in the closed disk of radius `candidate / 2`. -/
def diskGap (x : Coeffs) : Quadratic :=
  let q := (x.star.mul x).twiceReal
  ⟨32 * (-35) - q.a, 32 * (-57) - q.b, 32 * 75 - q.c⟩

theorem twiceNormSq (x : Coeffs) : (x.star.mul x).twiceReal.value = 512 * ‖x.point‖ ^ 2 := by
  calc
    _ = 2 * ‖x.value‖ ^ 2 := by
      rw [twiceReal_value, value_mul, value_star, mul_comm (conj x.value), mul_conj',
        ← ofReal_pow, ofReal_re]
    _ = _ := by norm_num [point, norm_div]; ring

theorem norm_point_le {x : Coeffs} (h : 0 ≤ x.diskGap.lower) :
    ‖x.point‖ ≤ candidate / 2 := by
  have hgap : x.diskGap.value = 32 * (75 * θ ^ 2 - 57 * θ - 35) - 512 * ‖x.point‖ ^ 2 := by
    rw [← twiceNormSq]
    simp only [diskGap, Quadratic.value]
    push_cast
    ring
  have h' := Quadratic.nonneg h
  rw [hgap, ← candidate_four_sq] at h'
  have hR : 0 ≤ candidate / 2 := by unfold candidate; positivity
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  nlinarith only [h']

theorem point_ne_zero {x : Coeffs} (h : 0 < (x.star.mul x).twiceReal.lower) :
    x.point ≠ 0 := by
  have hx := Quadratic.pos h
  rw [twiceNormSq] at hx
  intro he
  simp [he] at hx

/-- The signature of the oriented triangle area before multiplying by the positive sine. -/
def determinant (a b q : Coeffs) : Quadratic := ((b - a).star.mul (q - a)).imag

theorem determinant_value (a b q : Coeffs) :
    FoldedWalk.orientedArea a.point b.point q.point =
      (a.determinant b q).value * (ζ).im / 256 := by
  have hmul (x y : Coeffs) : conj x.point * y.point = conj x.value * y.value / 256 := by
    simp only [point, map_div₀, map_ofNat]
    ring
  rw [FoldedWalk.orientedArea, ← point_sub, ← point_sub, hmul, determinant, imag_value,
    value_mul, value_star]
  norm_num [Complex.div_im, Complex.normSq]

theorem orientedArea_nonneg {a b q : Coeffs} (h : 0 ≤ (a.determinant b q).lower) :
    0 ≤ FoldedWalk.orientedArea a.point b.point q.point := by
  rw [determinant_value]
  exact div_nonneg (mul_nonneg (Quadratic.nonneg h) zeta_im_pos.le) (by norm_num)

theorem orientedArea_pos {a b q : Coeffs} (h : 0 < (a.determinant b q).lower) :
    0 < FoldedWalk.orientedArea a.point b.point q.point := by
  rw [determinant_value]
  exact div_pos (mul_pos (Quadratic.pos h) zeta_im_pos) (by norm_num)

end Coeffs

/-- The four folded returns. -/
inductive ReturnType | A | B | C | D

/-- The normalized seed multiplied by 16. -/
def seedCoeffs : Coeffs := ⟨-32, 0, -36, 0, -24, -12, 0⟩

/-- The domain vertices, each given by 16 times its point. -/
def vertex : Fin 26 → Coeffs := ![
  ⟨-548, 208, -484, 100, -424, -84, 0⟩,
  ⟨0, -84, 124, -192, 124, -84, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-52, -52, 0, -72, -4, -72, 0⟩,
  ⟨156, 72, 124, 136, -4, 244, 0⟩,
  ⟨-744, 12, -484, -472, -64, -656, 0⟩,
  ⟨-32, 484, -252, 472, -220, 444, 0⟩,
  ⟨-32, -64, 40, -136, 72, -104, 0⟩,
  ⟨52, 20, 40, 72, -36, 104, 0⟩,
  ⟨-788, -272, -252, -768, -36, -796, 0⟩,
  ⟨-20, 0, 20, 0, -36, 36, 0⟩,
  ⟨64, -40, 88, 68, -76, 120, 0⟩,
  ⟨0, -108, 16, -68, 16, -108, 0⟩,
  ⟨4, 4, 0, -20, 32, -20, 0⟩,
  ⟨-32, 40, -16, -4, -4, 16, 0⟩,
  ⟨-12, 8, 4, -4, -8, 12, 0⟩,
  ⟨-120, 24, -64, 12, -116, 12, 0⟩,
  ⟨108, -68, 72, 84, -48, 76, 0⟩,
  ⟨24, -28, 4, 16, -8, -8, 0⟩,
  ⟨76, -28, 24, 40, 16, 12, 0⟩,
  ⟨24, -8, 8, -12, 36, -20, 0⟩,
  ⟨-32, 44, -8, 4, -16, 36, 0⟩,
  ⟨0, 24, 44, 20, -36, 88, 0⟩,
  ⟨-32, -88, -36, -84, 36, -160, 0⟩,
  ⟨-12, -64, -12, -64, 36, -108, 0⟩,
  ⟨-96, -24, -80, -132, 76, -192, 0⟩]

/-- Vertex indices in the order used by each polygon’s fan. -/
def vertexIndices : ReturnType → List (Fin 26)
  | .A => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | .B => [10, 11, 12, 2, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
  | .C => [20, 13, 14, 15, 16, 17, 18, 19]
  | .D => [10, 11, 12, 23, 24, 25, 21, 22]

def vertices (t : ReturnType) : List Coeffs := (vertexIndices t).map vertex

/-- The switch indices read from the starting vertex of each word. -/
def wordIndices : ReturnType → List ℕ
  | .A => [6, 0, 6, 5, 4, 3, 2, 1, 2]
  | .B => [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0]
  | .C => [6, 0, 6, 5, 3, 2, 1, 2]
  | .D => [6, 0, 6, 5, 4, 5, 6, 0, 6]

/-- The rotation and conjugation undoing the terminal chart after folding. -/
def postRotation : ReturnType → ℕ
  | .A => 6
  | .B => 2
  | .C => 6
  | .D => 0

def postConj : ReturnType → Bool
  | .A => true
  | .B => true
  | .C => true
  | .D => false

/-- Each substitution letter and its fan-triangle indices, in source vertex order. -/
def schedule : ReturnType → List (ReturnType × List ℕ)
  | .A => [(.A, [2, 2, 1, 1, 1, 5, 5, 5, 5, 5]),
      (.B, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
      (.C, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
      (.B, [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]),
      (.A, [8, 8, 7, 6, 5, 5, 5, 5, 5, 5]),
      (.B, [11, 11, 11, 12, 12, 12, 11, 11, 11, 11]),
      (.C, [4, 4, 5, 6, 6, 6, 3, 3, 3, 3]),
      (.B, [5, 5, 5, 5, 5, 5, 5, 5, 5, 5]),
      (.A, [5, 4, 3, 2, 2, 2, 5, 5, 5, 5])]
  | .B => [(.B, [3, 3, 3, 2, 1, 1, 1, 12, 11, 10, 3, 3, 3, 3]),
      (.C, [2, 2, 2, 2, 3, 4, 5, 6, 5, 5, 3, 3, 3, 3]),
      (.B, [9, 9, 9, 8, 7, 6, 5, 5, 5, 5, 6, 7, 8, 8])]
  | .C => [(.D, [2, 1, 1, 1, 6, 5, 3, 3]),
      (.B, [12, 11, 11, 11, 11, 11, 11, 12]),
      (.C, [6, 1, 1, 2, 2, 2, 2, 6]),
      (.B, [4, 3, 4, 5, 5, 5, 5, 5]),
      (.C, [1, 1, 1, 1, 1, 1, 1, 1]),
      (.B, [10, 9, 9, 9, 9, 9, 9, 10]),
      (.D, [5, 6, 6, 4, 3, 3, 3, 4])]
  | .D => [(.A, [2, 2, 2, 2, 5, 5, 5, 5]),
      (.B, [3, 3, 3, 3, 5, 5, 5, 4]),
      (.C, [2, 2, 2, 2, 2, 2, 2, 2]),
      (.B, [9, 9, 9, 9, 9, 9, 9, 9]),
      (.D, [6, 6, 6, 5, 3, 3, 3, 3]),
      (.B, [10, 10, 10, 10, 12, 12, 12, 11]),
      (.C, [2, 2, 2, 3, 6, 6, 6, 5]),
      (.B, [5, 5, 5, 5, 5, 5, 5, 5]),
      (.A, [5, 5, 5, 5, 3, 2, 2, 3])]

/-- One folded switch in the coefficient representation. -/
def foldStep (k : ℕ) (x : Coeffs) : Coeffs :=
  (Coeffs.rotateBy k ⟨16, 0, 0, 0, 0, 0, 0⟩) - x

theorem foldStep_point (k : ℕ) (x : Coeffs) :
    (foldStep k x).point = FoldedWalk.step 7 k x.point := by
  have h : (⟨16, 0, 0, 0, 0, 0, 0⟩ : Coeffs).point = 1 := by
    norm_num [Coeffs.point, Coeffs.value]
  rw [foldStep, Coeffs.point_sub, Coeffs.point_rotateBy, h, mul_one, FoldedWalk.step_apply]

/-- The endpoint after reading the switch indices in order. -/
def foldWord : List ℕ → Coeffs → Coeffs
  | [], x => x
  | k :: w, x => foldWord w (foldStep k x)

theorem foldWord_point (w : List ℕ) (x : Coeffs) :
    (foldWord w x).point = FoldedWalk.word 7 w x.point := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih => rw [foldWord, ih, foldStep_point, FoldedWalk.word_cons]

/-- The checker for membership of all folded word positions in the disk. -/
def wordCheck : List ℕ → Coeffs → Bool
  | [], x => decide (0 ≤ x.diskGap.lower)
  | k :: w, x => decide (0 ≤ x.diskGap.lower) && wordCheck w (foldStep k x)

theorem wordCheck_sound {w : List ℕ} {x : Coeffs} (h : wordCheck w x = true) :
    FoldedWalk.WordValid 7 (candidate / 2) w x.point := by
  induction w generalizing x with
  | nil =>
    rw [FoldedWalk.wordValid_nil]
    change decide (0 ≤ x.diskGap.lower) = true at h
    exact Coeffs.norm_point_le (x := x) (of_decide_eq_true h)
  | cons k w ih =>
    change (decide (0 ≤ x.diskGap.lower) && wordCheck w (foldStep k x)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hx, hw⟩ := h
    rw [FoldedWalk.wordValid_cons, ← foldStep_point k x]
    exact ⟨Coeffs.norm_point_le (x := x) (of_decide_eq_true hx), ih (x := foldStep k x) hw⟩

/-- The folded affine return on coefficient vectors. -/
def foldReturn (t : ReturnType) (x : Coeffs) : Coeffs :=
  let y := (foldWord (wordIndices t) (seedCoeffs + x)).rotateBy (postRotation t)
  (if postConj t then y.star else y) - seedCoeffs

noncomputable def returnMap (t : ReturnType) : ℂ →ᵃ[ℝ] ℂ :=
  FoldedWalk.offset 7 seedCoeffs.point (wordIndices t) (postRotation t) (postConj t)

theorem foldReturn_point (t : ReturnType) (x : Coeffs) :
    (foldReturn t x).point = returnMap t x.point := by
  rw [foldReturn, returnMap, FoldedWalk.offset_apply, Coeffs.point_sub, FoldedWalk.post_apply]
  cases postConj t <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Coeffs.point_star, Coeffs.point_rotateBy, foldWord_point, Coeffs.point_add]

/-- The positive contraction factor of the substitutions. -/
@[expose] public noncomputable def contraction : ℝ := 2 * θ ^ 2 - 3

/-- The contraction factor is positive. -/
public theorem contraction_pos : 0 < contraction := by
  have hl : (1246979 / 1000000 : ℝ) < θ :=
    lt_trans (by norm_num [Coeffs.boundNum, Coeffs.boundDen]) Coeffs.theta_interval.1
  have h := pow_lt_pow_left₀ hl (by norm_num) (by decide : 2 ≠ 0)
  unfold contraction
  nlinarith only [h]

/-- The contraction factor is strictly less than one. -/
public theorem contraction_lt_one : contraction < 1 := by
  have hr : θ < (1246980 / 1000000 : ℝ) :=
    lt_trans Coeffs.theta_interval.2 (by norm_num [Coeffs.boundNum, Coeffs.boundDen])
  have hθ : 0 ≤ θ := le_trans (by norm_num [Coeffs.boundNum, Coeffs.boundDen])
    Coeffs.theta_interval.1.le
  have h := pow_lt_pow_left₀ hr hθ (by decide : 2 ≠ 0)
  unfold contraction
  nlinarith only [h]

/-- The coefficients of minus the (unscaled) real contraction factor. -/
def scalingFactor : Coeffs := ⟨-1, 0, -2, 0, 0, -2, 0⟩

theorem scalingFactor_value : scalingFactor.value = (-contraction : ℝ) := by
  apply Complex.ext
  · rw [ofReal_re]
    have h := Coeffs.twiceReal_value scalingFactor
    norm_num [scalingFactor, Coeffs.twiceReal, Coeffs.Quadratic.value] at h
    unfold contraction scalingFactor
    linarith only [h]
  · rw [ofReal_im, ← Coeffs.imag_value]
    norm_num [scalingFactor, Coeffs.imag, Coeffs.Quadratic.value]

/-- Conjugation and contraction on the offset vectors. -/
def foldScale (x : Coeffs) : Coeffs := scalingFactor.mul x.star

theorem foldScale_point (x : Coeffs) :
    (foldScale x).point = FoldedWalk.scale contraction x.point := by
  rw [foldScale, Coeffs.point, Coeffs.value_mul, scalingFactor_value, mul_div_assoc,
    ← Coeffs.point, Coeffs.point_star, FoldedWalk.scale_apply, Complex.real_smul]

/-- The polygons with vertices interpreted as complex numbers. -/
noncomputable def polygonVertices (t : ReturnType) : List ℂ := (vertices t).map Coeffs.point

/-- Check the orientation and three side inequalities of the indicated fan triangle. -/
def triangleCheck (V : List Coeffs) (i : ℕ) (q : Coeffs) : Bool :=
  match V[0]?, V[i]?, V[i + 1]? with
  | some a, some b, some c =>
    decide (0 < (a.determinant b c).lower) && decide (0 ≤ (a.determinant b q).lower) &&
      decide (0 ≤ (b.determinant c q).lower) && decide (0 ≤ (c.determinant a q).lower)
  | _, _, _ => false

theorem triangleCheck_sound {V : List Coeffs} {i : ℕ} {q : Coeffs}
    (h : triangleCheck V i q = true) :
    q.point ∈ FoldedWalk.polygon (V.map Coeffs.point) := by
  unfold triangleCheck at h
  split at h
  next a b c ha hb hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine FoldedWalk.mem_polygon_of_orientedArea ?_ ?_ ?_
      (Coeffs.orientedArea_pos h.1.1.1) (Coeffs.orientedArea_nonneg h.1.1.2)
      (Coeffs.orientedArea_nonneg h.1.2) (Coeffs.orientedArea_nonneg h.2)
    · exact List.mem_map_of_mem (List.mem_of_getElem? ha)
    · exact List.mem_map_of_mem (List.mem_of_getElem? hb)
    · exact List.mem_map_of_mem (List.mem_of_getElem? hc)
  next => contradiction

/-- Check a substitution on one source vertex, including equality at its final offset. -/
def substitutionCheck (j : ℕ) : List (ReturnType × List ℕ) → Coeffs → Coeffs → Bool
  | [], q, r => decide (q.normalize = r.normalize)
  | (t, row) :: l, q, r =>
    match row[j]? with
    | some i => triangleCheck (vertices t) i q && substitutionCheck j l (foldReturn t q) r
    | none => false

theorem substitutionCheck_sound {j : ℕ} {l : List (ReturnType × List ℕ)} {q r : Coeffs}
    (h : substitutionCheck j l q r = true) :
    FoldedWalk.IsComposite returnMap polygonVertices (l.map Prod.fst) q.point r.point := by
  induction l generalizing q with
  | nil =>
    have he : q.normalize = r.normalize := of_decide_eq_true h
    simpa only [List.map_nil, FoldedWalk.isComposite_nil, Coeffs.point_normalize] using
      congrArg Coeffs.point he
  | cons p l ih =>
    rcases p with ⟨t, row⟩
    unfold substitutionCheck at h
    split at h
    next i _ =>
      rw [Bool.and_eq_true] at h
      exact ⟨triangleCheck_sound h.1, foldReturn_point t q ▸ ih h.2⟩
    next => contradiction

/-- Check the word and substitution at every vertex of one polygon. -/
def certificateCheck (t : ReturnType) : Bool :=
  (vertices t).zipIdx.all fun (x, j) ↦
    wordCheck (wordIndices t) (seedCoeffs + x) &&
      substitutionCheck j (schedule t) (foldScale x) (foldScale (foldReturn t x))

theorem certificateCheck_all (t : ReturnType) : certificateCheck t = true := by
  cases t <;> decide +kernel

theorem certificateCheck_vertex (t : ReturnType) {x : ℂ} (hx : x ∈ polygonVertices t) :
    FoldedWalk.WordValid 7 (candidate / 2) (wordIndices t) (seedCoeffs.point + x) ∧
      FoldedWalk.IsComposite returnMap polygonVertices ((schedule t).map Prod.fst)
        (FoldedWalk.scale contraction x) (FoldedWalk.scale contraction (returnMap t x)) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  have h := List.all_eq_true.mp (certificateCheck_all t) (v, j)
    (List.mem_zipIdx_iff_getElem?.mpr hj)
  rw [Bool.and_eq_true] at h
  refine ⟨Coeffs.point_add seedCoeffs v ▸ wordCheck_sound h.1, ?_⟩
  have hs := substitutionCheck_sound h.2
  rwa [foldScale_point, foldScale_point, foldReturn_point] at hs

theorem zero_mem_polygonVertices_A : (0 : ℂ) ∈ polygonVertices .A := by
  rw [← Coeffs.point_zero]
  apply List.mem_map_of_mem
  decide +kernel

theorem returnMap_A_zero_ne : returnMap .A 0 ≠ 0 := by
  rw [← show (foldReturn .A 0).point = returnMap .A 0 by
    rw [foldReturn_point, Coeffs.point_zero]]
  apply Coeffs.point_ne_zero
  decide +kernel

theorem seedCoeffs_point :
    seedCoeffs.point = (-5 + 3 * ζ - 6 * ζ ^ 2 + 3 * ζ ^ 3 - 3 * ζ ^ 4 + 3 * ζ ^ 6) / 4 := by
  norm_num [seedCoeffs, Coeffs.point, Coeffs.value]
  linear_combination (-3 / 4 : ℂ) * Coeffs.sum_zeta

@[expose] public section

/-- The physical seed for the folded returns at the candidate order-seven radius. -/
noncomputable def seed : ℂ :=
  FoldedWalk.physical ((-5 + 3 * ζ - 6 * ζ ^ 2 + 3 * ζ ^ 3 - 3 * ζ ^ 4 + 3 * ζ ^ 6) / 4)

private theorem seed_normalized : (seed + 1) / 2 = seedCoeffs.point := by
  rw [seed, ← seedCoeffs_point, FoldedWalk.physical]
  ring

/-- The seed carried to the first contact of the normalized three-disk region. -/
noncomputable def inductionContact : ℂ := ζ ^ 2 * ((seed + 1) / 2)

/-- The first contact lies on the circle of normalized candidate radius about zero. -/
theorem norm_inductionContact : ‖inductionContact‖ = candidate / 2 := by
  have hζ : ‖ζ‖ = 1 := Letter.norm_factor 7 .aInv
  rw [inductionContact, seed_normalized, norm_mul, norm_pow, hζ, one_pow, one_mul]
  have h := Coeffs.twiceNormSq seedCoeffs
  have hq : (seedCoeffs.star.mul seedCoeffs).twiceReal = ⟨-1120, -1824, 2400⟩ := rfl
  rw [hq] at h
  norm_num [Coeffs.Quadratic.value] at h
  have hR : 0 ≤ candidate / 2 := by unfold candidate; positivity
  apply (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1
  nlinarith only [h, candidate_four_sq]

/-- The first contact belongs to the normalized three-disk region at the candidate radius. -/
theorem inductionContact_mem_region : inductionContact ∈ region 7 candidate := by
  have hcontact : (seedCoeffs.rotateBy 2).point = inductionContact := by
    rw [Coeffs.point_rotateBy, inductionContact, seed_normalized]
  have h₁ : (⟨16, 0, 0, 0, 0, 0, 0⟩ : Coeffs).point = 1 := by
    norm_num [Coeffs.point, Coeffs.value]
  have hζ : (⟨0, 16, 0, 0, 0, 0, 0⟩ : Coeffs).point = ζ := by
    norm_num [Coeffs.point, Coeffs.value]
  refine ⟨⟨norm_inductionContact.le, ?_⟩, ?_⟩
  · change ‖1 - inductionContact‖ ≤ candidate / 2
    rw [← h₁, ← hcontact, ← Coeffs.point_sub]
    exact Coeffs.norm_point_le (by decide +kernel)
  · change ‖ζ - inductionContact‖ ≤ candidate / 2
    rw [← hζ, ← hcontact, ← Coeffs.point_sub]
    exact Coeffs.norm_point_le (by decide +kernel)

/-- The physical seed is algebraic over the rationals. -/
theorem isAlgebraic_seed : IsAlgebraic ℚ seed := by
  have hpow := FoldedWalk.zeta_pow_order (n := 7) (by decide)
  have hz : IsIntegral ℚ ζ := IsIntegral.of_pow (n := 7) (by decide) (hpow ▸ isIntegral_one)
  refine IsIntegral.isAlgebraic ?_
  unfold seed FoldedWalk.physical
  have h (k : ℕ) : IsIntegral ℚ (k : ℂ) := isIntegral_natCast k
  have hdiv : IsIntegral ℚ (4 : ℂ)⁻¹ := by
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (1 / 4 : ℚ)))
  rw [div_eq_mul_inv]
  refine ((h 2).mul (IsIntegral.mul ?_ hdiv)).sub isIntegral_one
  have h₃ (j : ℕ) := (h 3).mul (hz.pow j)
  simpa only [pow_one, Nat.cast_ofNat] using
    (((((h 5).neg.add (h₃ 1)).sub ((h 6).mul (hz.pow 2))).add (h₃ 3)).sub (h₃ 4)).add (h₃ 6)

/-- The order-seven orbit of the explicit seed is infinite at the candidate radius. -/
theorem infinite_orbit_candidate : (orbit 7 7 candidate candidate seed).Infinite := by
  rw [seed, ← seedCoeffs_point]
  exact FoldedWalk.infinite_orbit_of_certificate (by decide) contraction_pos contraction_lt_one
    wordIndices postRotation postConj polygonVertices (fun t ↦ (schedule t).map Prod.fst)
    (fun t x hx ↦ (certificateCheck_vertex t hx).1)
    (fun t x hx ↦ (certificateCheck_vertex t hx).2)
    zero_mem_polygonVertices_A returnMap_A_zero_ne

/-- The four-move component of the first contact is infinite at the candidate radius. -/
theorem infinite_reachOn_inductionContact :
    {z | ReachOn (region 7 candidate) (FourStep 7) inductionContact z}.Infinite := by
  apply ThreeReflections.infinite_reachOn_of_infinite_orbit (by decide) inductionContact_mem_region
  have hleft : FoldedWalk.physical inductionContact ∈ leftDisk candidate :=
    FoldedWalk.physical_mem_leftDisk.2 norm_inductionContact.le
  have hturn : (permA 7 candidate ^ 2) (FoldedWalk.physical inductionContact) = seed := by
    rw [Equiv.Perm.coe_pow, show (permA 7 candidate : ℂ → ℂ) =
      diskRotation 7 leftCenter candidate from rfl, iterate_diskRotation_of_mem hleft,
      iterate_rotation]
    change -1 + Letter.factor 7 .a ^ 2 * ((2 * inductionContact - 1) - (-1)) = seed
    rw [inductionContact]
    calc
      _ = Letter.factor 7 .a ^ 2 * ζ ^ 2 * (seed + 1) - 1 := by ring
      _ = seed := by rw [FoldedWalk.factor_pow_mul_zeta_pow, one_mul, add_sub_cancel_right]
  have hmem : seed ∈ orbit 7 7 candidate candidate (FoldedWalk.physical inductionContact) := by
    rw [← hturn]
    exact apply_mem_orbit (pow_mem (permA_mem_GG 7 7 candidate candidate) 2)
      (mem_orbit_self _ _ _ _ _)
  rw [← orbit_eq_of_mem hmem]
  exact infinite_orbit_candidate

/-- The order-seven disk rotation group is infinite at the candidate radius. -/
theorem infinite_GG_candidate : Infinite (GG 7 7 candidate candidate) :=
  infinite_GG_of_infinite_orbit infinite_orbit_candidate

/-- The order-seven critical radius is at most the candidate. -/
theorem criticalRadius_le_candidate : criticalRadius 7 ≤ candidate :=
  criticalRadius_le infinite_GG_candidate

end

end TDCSG.Seven
