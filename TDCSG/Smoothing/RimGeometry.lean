/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimBounds

/-!
# Recovering points and turns from the two squared radii
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h x y u s t : ℝ} {z : ℂ}

/-- The point with scaled squared radii `x,y` and sign `s`. -/
def vertex (h s x y : ℝ) : ℂ := phase (s * angle h x y) * radius h x

theorem vertex_sq (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (s y : ℝ) :
    ‖vertex h s x y‖ ^ 2 = 1 + h * x := by
  rw [vertex, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, radius_sq hh hs hx]

theorem coord_vertex (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (s y : ℝ) :
    coord h (vertex h s x y) = x := by
  rw [coord, vertex_sq hh hs hx, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']

private theorem vertex_parts (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (hsig : |s| = 1) :
    2 * (vertex h s x y).re = 1 + h * (x - y) ∧ 0 < s * (vertex h s x y).im := by
  obtain ⟨hl, hu⟩ := cosine_bounds hh hs hx hy
  have ha : 2 * π * (s * angle h x y) = s * Real.arccos (cosine h x y) := by
    unfold angle
    field_simp
  have hc := Real.cos_arccos (x := cosine h x y) (by linarith) (by linarith)
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr (by linarith : cosine h x y < 1)) (Real.arccos_lt_pi.mpr (by linarith))
  have hr : 0 < radius h x := by linarith [(radius_bounds hh hs hx).1]
  simp only [vertex, phase, Circle.coe_exp, ha, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rcases (abs_eq (by norm_num)).mp hsig with rfl | rfl <;>
    simp only [neg_mul, one_mul, Real.cos_neg, Real.sin_neg, hc, neg_neg] <;> constructor
  · linarith [cosine_mul hh hs hx y]
  · positivity
  · linarith [cosine_mul hh hs hx y]
  · linarith [mul_pos hsin hr]

theorem vertex_sign (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (hsig : |s| = 1) : 0 < s * (vertex h s x y).im :=
  (vertex_parts hh hs hx hy hsig).2

theorem opposite_sq (z : ℂ) : ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- The signed point is determined by its distances to the two centres. -/
theorem eq_vertex (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (hsig : |s| = 1) (hz : ‖z‖ ^ 2 = 1 + h * x) (hw : ‖1 - z‖ ^ 2 = 1 + h * y)
    (hi : 0 < s * z.im) : z = vertex h s x y := by
  obtain ⟨hr, hi'⟩ := vertex_parts hh hs hx hy hsig
  have er : z.re = (vertex h s x y).re := by linarith [opposite_sq z]
  have e := hz.trans (vertex_sq hh hs hx s y).symm
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, er,
    add_right_inj, ← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at e
  refine Complex.ext er (e.resolve_right fun he ↦ ?_)
  rw [he, mul_neg] at hi
  linarith

theorem reflect_vertex (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (hsig : |s| = 1) : 1 - vertex h s x y = vertex h (-s) y x := by
  obtain ⟨hr, hi⟩ := vertex_parts hh hs hx hy hsig
  apply eq_vertex hh hs hy hx (by rwa [abs_neg])
  · rw [opposite_sq, vertex_sq hh hs hx]
    linarith
  · rw [sub_sub_cancel, vertex_sq hh hs hx]
  · simpa using hi

private theorem phase_iff (a b c : ℝ) :
    phase a * phase b = phase (-c) ↔ ∃ m : ℤ, a = m - (b + c) := by
  have he : phase (-c) * phase c = 1 := by rw [← phase_add, neg_add_cancel, phase_zero]
  have hn : phase c ≠ 0 := right_ne_zero_of_mul_eq_one he
  rw [← mul_left_inj' hn, he, ← phase_add, ← phase_add, phase_eq_one_iff]
  exact exists_congr fun m ↦ by constructor <;> intro h <;> linarith

/-- A physical step between these two reconstructed points is precisely an
integer winding condition. -/
theorem step_vertex_iff (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hu : |u| ≤ 3)
    (ht : |t| = 1) (s y : ℝ) :
    step 1 (turns h) (vertex h s x y) = vertex h t u x ↔
      ∃ m : ℤ, turn x = m - (s * angle h x y + t * angle h x u) := by
  have hr : (radius h x : ℂ) ≠ 0 := by
    exact_mod_cast (show radius h x ≠ 0 by linarith [(radius_bounds hh hs hx).1])
  have he : turns h ‖vertex h s x y‖ = turn x :=
    congrArg turn (coord_vertex hh hs hx s y)
  have swap (a b : ℂ) : 1 - a = b ↔ a = 1 - b := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]
  rw [step, swap, reflect_vertex hh hs hu hx ht, twist, sub_zero, zero_add,
    he, one_mul, vertex, vertex, neg_mul, ← mul_assoc, mul_left_inj' hr, phase_iff]

end

end TDCSG.Smoothing.Horseshoe.Rim
