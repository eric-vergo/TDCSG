/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.TangentBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quantitative separation and angle bounds at tangency

The squared-height bound allows comparison of the square roots without
differentiating near the tangent line.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Tangent

noncomputable section

variable {N h x y u v d : ℝ}

theorem mem_unit (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) : x ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < 1 / (2 * N) := by positivity
  exact ⟨hp.trans_le hx.1, by linarith [hx.2]⟩

private theorem reflect_mem {x : ℝ}
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) :
    1 - x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)) :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem logOdds_upper (hN : 1 ≤ N)
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) : logOdds x ≤ 2 * N := by
  have hxp := (mem_unit hN hx).1
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith [(mem_unit hN hx).2]) hxp)).trans ?_
  have hb : 1 ≤ x * (2 * N) := (div_le_iff₀ (by positivity : 0 < 2 * N)).mp hx.1
  have hr : (1 - x) / x ≤ 2 * N := (div_le_iff₀ hxp).mpr (by linarith)
  linarith

private theorem abs_logOdds (hN : 1 ≤ N)
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) : |logOdds x| ≤ 2 * N := by
  have hl := logOdds_upper hN (reflect_mem hx)
  rw [logOdds_reflect] at hl
  exact abs_le.mpr ⟨by linarith, logOdds_upper hN hx⟩

private theorem log_diff (hN : 1 ≤ N)
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)))
    (hy : y ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) (hxy : x ≤ y) :
    y - x ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ 2 * N * (y - x) := by
  have hx' := mem_unit hN hx
  have hy' := mem_unit hN hy
  have hl := Real.log_le_sub_one_of_pos (div_pos hx'.1 hy'.1)
  have hu := Real.log_le_sub_one_of_pos (div_pos hy'.1 hx'.1)
  rw [Real.log_div hx'.1.ne' hy'.1.ne'] at hl
  rw [Real.log_div hy'.1.ne' hx'.1.ne'] at hu
  have hp : 1 ≤ x * (2 * N) := (div_le_iff₀ (by positivity : 0 < 2 * N)).mp hx.1
  constructor
  · have ht : y - x ≤ (y - x) / y := by
      rw [le_div_iff₀ hy'.1]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hxy) hy'.2.le
    have he' : (y - x) / y = -(x / y - 1) := by rw [sub_div, div_self hy'.1.ne']; ring
    rw [he'] at ht
    linarith
  · have he : y / x - 1 = (y - x) / x := by rw [sub_div, div_self hx'.1.ne']
    rw [he] at hu
    refine hu.trans ((div_le_iff₀ hx'.1).mpr ?_)
    calc
      y - x = (y - x) * 1 := by ring
      _ ≤ (y - x) * (x * (2 * N)) := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hxy)
      _ = 2 * N * (y - x) * x := by ring

private theorem logOdds_diff (hN : 1 ≤ N)
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)))
    (hy : y ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) (hxy : x ≤ y) :
    2 * (y - x) ≤ logOdds x - logOdds y ∧
      logOdds x - logOdds y ≤ 4 * N * (y - x) := by
  have ha := log_diff hN hx hy hxy
  have hb := log_diff hN (reflect_mem hy) (reflect_mem hx) (by linarith : 1 - y ≤ 1 - x)
  rw [logOdds, logOdds,
    Real.log_div (by linarith [(mem_unit hN hx).2]) (mem_unit hN hx).1.ne',
    Real.log_div (by linarith [(mem_unit hN hy).2]) (mem_unit hN hy).1.ne']
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem logOdds_close (hN : 1 ≤ N)
    (hx : x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)))
    (hy : y ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N))) (hd : |x - y| ≤ d) :
    |logOdds x - logOdds y| ≤ 4 * N * d := by
  suffices he : ∀ a b : ℝ, a ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)) →
      b ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)) → a ≤ b → b - a ≤ d →
      |logOdds a - logOdds b| ≤ 4 * N * d by
    rcases le_total x y with h | h
    · exact he _ _ hx hy h (by linarith [(abs_le.mp hd).1])
    · rw [abs_sub_comm]
      exact he _ _ hy hx h (le_of_abs_le hd)
  intro a b ha hb hab hd'
  obtain ⟨hl, hu⟩ := logOdds_diff hN ha hb hab
  rw [abs_of_nonneg (hl.trans' (by linarith))]
  exact hu.trans (mul_le_mul_of_nonneg_left hd' (by positivity))

private theorem width_linear (hN : 1 ≤ N) (hh : 0 < h) (hw : 4096 * N ^ 3 * h ≤ 1) :
    N * h ≤ 1 / 4096 := by
  have hn : N ≤ N ^ 3 := by
    calc
      N = N * 1 := by ring
      _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = N ^ 3 := by ring
  linarith [mul_le_mul_of_nonneg_right hn hh.le]

private theorem logOdds_sum_lower (hN : 1 ≤ N) (ha : Admissible N x y) :
    1 / N ≤ logOdds x + logOdds y := by
  have he : x ≤ 1 - y := by linarith [ha.2.2, show 0 ≤ 1 / (2 * N) by positivity]
  have hl := (logOdds_diff hN ha.1 (reflect_mem ha.2.1) he).1
  rw [logOdds_reflect] at hl
  have hd : (1 : ℝ) / N = 2 * (1 / (2 * N)) := by ring
  linarith [ha.2.2]

/-- The two intersections are strictly separated from each other and from the vertical
lines through the centres. -/
theorem geometry_bounds (hN : 1 ≤ N) (hh : 0 < h) (hw : 4096 * N ^ 3 * h ≤ 1)
    (ha : Admissible N x y) :
    1 / 3 ≤ horizontal h x y ∧ 1 / 3 ≤ 1 - horizontal h x y ∧
      h / (4 * N) ≤ heightSq h x y ∧ heightSq h x y ≤ 2 * N * h := by
  have hx := abs_le.mp (abs_logOdds hN ha.1)
  have hy := abs_le.mp (abs_logOdds hN ha.2.1)
  have hdiff : |h * (logOdds x - logOdds y) / 2| ≤ 2 * N * h := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hh, div_le_iff₀]
    · have hb : |logOdds x - logOdds y| ≤ 4 * N := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [mul_le_mul_of_nonneg_left hb hh.le]
    · norm_num
  have hsq : (h * (logOdds x - logOdds y) / 2) ^ 2 ≤ (2 * N * h) ^ 2 :=
    sq_le_sq.mpr (hdiff.trans_eq (abs_of_nonneg (by positivity)).symm)
  have hsml : (2 * N * h) ^ 2 ≤ h / (4 * N) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (2 * N * h) ^ 2 * (4 * N) = h * (16 * N ^ 3 * h) := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (by linarith) hh.le
      _ = _ := by ring
  have hsum := mul_le_mul_of_nonneg_left (logOdds_sum_lower hN ha) hh.le
  have hsum' := mul_le_mul_of_nonneg_left (show logOdds x + logOdds y ≤ 4 * N by linarith) hh.le
  have hab := abs_le.mp hdiff
  have hw' := width_linear hN hh hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold horizontal
    linarith
  · unfold horizontal
    linarith
  · unfold heightSq
    rw [show h / (4 * N) = h * (1 / N) / 4 by ring] at hsml ⊢
    linarith [hsq.trans hsml]
  · unfold heightSq
    linarith [sq_nonneg (h * (logOdds x - logOdds y) / 2)]

private theorem sqrt_height_bounds (hN : 1 ≤ N) (hh : 0 < h)
    (hw : 4096 * N ^ 3 * h ≤ 1) (ha : Admissible N x y) :
    32 * N * h ≤ √(heightSq h x y) ∧ √(heightSq h x y) ≤ 1 / (32 * N) := by
  obtain ⟨_, _, hl, hu⟩ := geometry_bounds hN hh hw ha
  constructor
  · apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by positivity)]
    calc
      (32 * N * h) ^ 2 * (4 * N) = h * (4096 * N ^ 3 * h) := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left hw hh.le
      _ = _ := by ring
  · apply Real.sqrt_le_iff.mpr ⟨by positivity, hu.trans ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [show 2 * N * h * (32 * N) ^ 2 = (4096 * N ^ 3 * h) / 2 by ring]

private theorem arctan_close (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun t ↦ 1 / (1 + t ^ 2))
    (fun t (_ : t ∈ (univ : Set ℝ)) ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    (C := 1) (fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                           exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg t]))
    (convex_univ (𝕜 := ℝ) (E := ℝ)) (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using he

private theorem angle_eq_arctan {z : ℂ} (hz : 0 < z.re) :
    angle z = Real.arctan (z.im / z.re) / (2 * π) := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [angle, ← Complex.tan_arg, Real.arctan_tan ha.1 ha.2]

private theorem angle_small {z : ℂ} (hN : 1 ≤ N) (hr : 1 / 3 ≤ z.re)
    (hi : |z.im| ≤ 1 / (32 * N)) : |angle z| ≤ 1 / (64 * N) := by
  have hq : |z.im / z.re| ≤ 3 * (1 / (32 * N)) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < z.re), div_le_iff₀ (by linarith : 0 < z.re)]
    have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ 3 * (1 / (32 * N)) by positivity)
    exact hi.trans (by linarith)
  have ha := arctan_close (z.im / z.re) 0
  rw [Real.arctan_zero, sub_zero, sub_zero] at ha
  rw [angle_eq_arctan (by linarith : 0 < z.re), abs_div,
    abs_of_pos (by positivity : 0 < 2 * π), div_le_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_right (show 6 ≤ 2 * π by linarith [Real.pi_gt_three])
    (show 0 ≤ 1 / (64 * N) by positivity)
  exact ha.trans (hq.trans (by
    calc
      3 * (1 / (32 * N)) = 6 * (1 / (64 * N)) := by ring
      _ ≤ _ := by simpa only [mul_comm (2 * π)] using hp))

/-- Each incoming or outgoing argument is small compared with one winding bin. -/
theorem angle_bounds (hN : 1 ≤ N) (hh : 0 < h) (hw : 4096 * N ^ 3 * h ≤ 1)
    (ha : Admissible N x y) (s : Bool) :
    |angle (vertex h s x y)| ≤ 1 / (64 * N) ∧
      |angle (1 - vertex h s x y)| ≤ 1 / (64 * N) := by
  obtain ⟨hr, hr', _, _⟩ := geometry_bounds hN hh hw ha
  have hi : |(vertex h s x y).im| ≤ 1 / (32 * N) := by
    have hs : |side s| = 1 := by cases s <;> norm_num [side]
    change |side s * √(heightSq h x y)| ≤ _
    rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (sqrt_height_bounds hN hh hw ha).2
  exact ⟨angle_small hN hr hi, angle_small hN (by simpa [vertex] using hr')
    (by simpa using hi)⟩

private theorem geometry_close (hN : 1 ≤ N) (hh : 0 < h) (hw : 4096 * N ^ 3 * h ≤ 1)
    (ha : Admissible N x y) (hb : Admissible N u v) (hx : |x - u| ≤ d) (hy : |y - v| ≤ d) :
    |horizontal h x y - horizontal h u v| ≤ d / 1024 ∧
      |√(heightSq h x y) - √(heightSq h u v)| ≤ 5 * d / 64 := by
  let a := h * (logOdds x - logOdds y) / 2
  let b := h * (logOdds u - logOdds v) / 2
  let c := h * (logOdds x + logOdds y) / 2
  let e := h * (logOdds u + logOdds v) / 2
  have hd := (abs_nonneg _).trans hx
  have hx' := logOdds_close hN ha.1 hb.1 hx
  have hy' := logOdds_close hN ha.2.1 hb.2.1 hy
  have hlinear := width_linear hN hh hw
  have hab : |a - b| ≤ 4 * N * h * d := by
    have heq : a - b = h / 2 * ((logOdds x - logOdds u) - (logOdds y - logOdds v)) := by
      dsimp [a, b]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (add_le_add hx' hy') (show 0 ≤ h / 2 by positivity)]
  have hce : |c - e| ≤ 4 * N * h * d := by
    have heq : c - e = h / 2 * ((logOdds x - logOdds u) + (logOdds y - logOdds v)) := by
      dsimp [c, e]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (add_le_add hx' hy') (show 0 ≤ h / 2 by positivity)]
  have hab' : |a + b| ≤ 1 / 4 := by
    have hbound {r t : ℝ} (hm : Admissible N r t) :
        |h * (logOdds r - logOdds t) / 2| ≤ 2 * N * h := by
      have hr := abs_logOdds hN hm.1
      have ht := abs_logOdds hN hm.2.1
      have he := (abs_sub (logOdds r) (logOdds t)).trans (add_le_add hr ht)
      rw [abs_div, abs_mul, abs_of_pos hh, show |(2 : ℝ)| = 2 by norm_num]
      exact (div_le_iff₀ (by norm_num)).mpr (by
        linarith [mul_le_mul_of_nonneg_left he hh.le])
    exact (abs_add_le _ _).trans (by linarith [hbound ha, hbound hb])
  have hsq : |a ^ 2 - b ^ 2| ≤ N * h * d := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
    exact (mul_le_mul hab hab' (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl)
  have hheight : |heightSq h x y - heightSq h u v| ≤ 5 * N * h * d := by
    change |c - a ^ 2 - (e - b ^ 2)| ≤ _
    rw [show c - a ^ 2 - (e - b ^ 2) = (c - e) - (a ^ 2 - b ^ 2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  constructor
  · have heq : horizontal h x y - horizontal h u v = a - b := by
      unfold horizontal
      dsimp [a, b]
      ring
    rw [heq]
    exact hab.trans (by linarith [mul_le_mul_of_nonneg_right hlinear hd])
  · have hsa := (sqrt_height_bounds hN hh hw ha).1
    have hsb := (sqrt_height_bounds hN hh hw hb).1
    have he : |√(heightSq h x y) - √(heightSq h u v)| *
        (√(heightSq h x y) + √(heightSq h u v)) =
        |heightSq h x y - heightSq h u v| := by
      rw [← abs_of_nonneg (show 0 ≤ √(heightSq h x y) + √(heightSq h u v) by positivity),
        ← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt, Real.sq_sqrt]
      · exact (by positivity : 0 ≤ h / (4 * N)).trans (geometry_bounds hN hh hw hb).2.2.1
      · exact (by positivity : 0 ≤ h / (4 * N)).trans (geometry_bounds hN hh hw ha).2.2.1
    apply le_of_mul_le_mul_right (a := 64 * N * h) _ (by positivity)
    calc
      _ ≤ |√(heightSq h x y) - √(heightSq h u v)| *
          (√(heightSq h x y) + √(heightSq h u v)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := he
      _ ≤ _ := hheight
      _ = _ := by ring

private theorem angle_close_of_parts {z w : ℂ} (hd : 0 ≤ d)
    (hz : 1 / 3 ≤ z.re) (hw : 1 / 3 ≤ w.re) (hi : |w.im| ≤ 1 / 32)
    (hr : |z.re - w.re| ≤ d / 1024) (hs : |z.im - w.im| ≤ 5 * d / 64) :
    |angle z - angle w| ≤ d / 16 := by
  have hz' : 0 < z.re := by linarith
  have hw' : 0 < w.re := by linarith
  let r := w.im / w.re
  have hq : |r| ≤ 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos hw', div_le_one hw']
    linarith
  have heq : z.im / z.re - w.im / w.re = ((z.im - w.im) - r * (z.re - w.re)) / z.re := by
    dsimp [r]
    field_simp [hz'.ne', hw'.ne']
    ring
  have he : |z.im / z.re - w.im / w.re| ≤ 6 * (d / 16) := by
    rw [heq, abs_div, abs_of_pos hz', div_le_iff₀ hz']
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul hq hr (abs_nonneg _) zero_le_one
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 6 * (d / 16) by positivity)
    linarith
  rw [angle_eq_arctan hz', angle_eq_arctan hw', ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 2 * π), div_le_iff₀ (by positivity)]
  exact (arctan_close _ _).trans (he.trans (by
    have hp := mul_le_mul_of_nonneg_left (show 6 ≤ 2 * π by linarith [Real.pi_gt_three])
      (show 0 ≤ d / 16 by positivity)
    linarith))

/-- Both arguments are uniformly Lipschitz in the two activation coordinates. -/
theorem angle_close (hN : 1 ≤ N) (hh : 0 < h) (hw : 4096 * N ^ 3 * h ≤ 1)
    (ha : Admissible N x y) (hb : Admissible N u v) (hx : |x - u| ≤ d) (hy : |y - v| ≤ d)
    (s : Bool) :
    |angle (vertex h s x y) - angle (vertex h s u v)| ≤ d / 16 ∧
      |angle (1 - vertex h s x y) - angle (1 - vertex h s u v)| ≤ d / 16 := by
  obtain ⟨hr, hr', _, _⟩ := geometry_bounds hN hh hw ha
  obtain ⟨hw₁, hw₂, _, _⟩ := geometry_bounds hN hh hw hb
  obtain ⟨hl, hi⟩ := geometry_close hN hh hw ha hb hx hy
  have hside : |side s| = 1 := by cases s <;> norm_num [side]
  have hs : |(vertex h s u v).im| ≤ 1 / 32 := by
    change |side s * √(heightSq h u v)| ≤ _
    rw [abs_mul, hside, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (sqrt_height_bounds hN hh hw hb).2.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
  have ht : |(vertex h s x y).im - (vertex h s u v).im| ≤ 5 * d / 64 := by
    change |side s * √(heightSq h x y) - side s * √(heightSq h u v)| ≤ _
    rwa [← mul_sub, abs_mul, hside, one_mul]
  refine ⟨angle_close_of_parts ((abs_nonneg _).trans hx) hr hw₁ hs hl ht,
    angle_close_of_parts ((abs_nonneg _).trans hx) ?_ ?_ ?_ ?_ ?_⟩
  · simpa [vertex] using hr'
  · simpa [vertex] using hw₂
  · simpa using hs
  · simpa only [Complex.sub_re, Complex.one_re, sub_sub_sub_cancel_left, abs_sub_comm, vertex]
      using hl
  · simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_sub_neg, abs_sub_comm, vertex]
      using ht

end

end TDCSG.Smoothing.Tangent
