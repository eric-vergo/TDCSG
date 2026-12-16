/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimResolution
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Resolving large stays on the logistic rim
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h ε : ℝ} {z w : ℤ → ℂ} {p q : Itinerary}

/-- A stay with winding other than one. -/
def largeStay (c : Option Bool) : Bool := decide (c = some false)

private theorem inverse_gap {s : ℝ} (hs : |s| = 1) (a b : Option Bool) :
    (largeStay a = largeStay b → |inverse (level s a) - inverse (level s b)| ≤ 694 / 1000) ∧
    (largeStay a ≠ largeStay b → 1609 / 1000 ≤ |inverse (level s a) - inverse (level s b)|) := by
  have h₂ : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h₅ : Real.log (1 / 5) = -Real.log 5 := by rw [one_div, Real.log_inv]
  rcases (abs_eq (by norm_num)).mp hs with rfl | rfl <;>
    rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    norm_num [largeStay, inverse, level, h₂, h₅, abs_le, le_abs] <;>
    first | left; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
          | right; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
          | constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem inverse_error {s x : ℝ} (hs : |s| = 1) (c : Option Bool)
    (ht : turn x ∈ Icc (1 / 4 : ℝ) (7 / 4)) (hx : |turn x - level s c| ≤ 25 * h / 12) :
    |x - inverse (level s c)| ≤ 50 * h / 3 := by
  have hl : level s c ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
    rcases (abs_eq (by norm_num)).mp hs with rfl | rfl <;>
      rcases c with _ | (_ | _) <;> norm_num [level]
  have he := inverse_close ht hl
  rw [inverse_turn] at he
  linarith

private theorem coord_gap (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j k : ℤ) (hu : upper p j = upper q j) (hk : k = j - 1 ∨ k = j) :
    (largeStay (mark p k) = largeStay (mark q k) →
      |coord h (z k) - coord h (w k)| ≤ 7 / 10) ∧
    (largeStay (mark p k) ≠ largeStay (mark q k) →
      8 / 5 ≤ |coord h (z k) - coord h (w k)|) := by
  have hs' : h ≤ 1 / 100 := by linarith
  have bound {r : Itinerary} {v : ℤ → ℂ} (hv : Orbit h v) (hd : Reads h r v)
      (he : upper r j = upper p j) :
      |coord h (v k) - inverse (level (p.val j).1 (mark r k))| ≤ 50 * h / 3 := by
    have hb := target_mem hh hs' r.property hv.1 k
    rw [← (hd k).2] at hb
    apply inverse_error (p.property j).abs_sign _ hb
    rw [show (p.val j).1 = (r.val j).1 by rw [sign_of_upper, sign_of_upper r, he]]
    rcases hk with rfl | rfl
    · simpa only [sub_add_cancel] using (turn_level hh hs' hv hd (j - 1)).2
    · exact (turn_level hh hs' hv hd _).1
  have ha := abs_le.mp (bound hz hr rfl)
  have hb := abs_le.mp (bound hw ht hu.symm)
  have hc := inverse_gap (p.property j).abs_sign (mark p k) (mark q k)
  constructor
  · intro he
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hc.1 he)]
  · intro he
    rcases le_abs.mp (hc.2 he) with e | e
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

private theorem small_dist {a b : ℂ}
    (hr : |a.re + b.re - 1| ≤ 3 / 100) (hi : 7 / 5 ≤ |a.im + b.im|)
    (hx : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 7 * h / 10)
    (hy : |‖1 - a‖ ^ 2 - ‖1 - b‖ ^ 2| ≤ 7 * h / 10) :
    dist a b ≤ 73 * h / 100 := by
  have hsum : |a.re - b.re| + |(‖a‖ ^ 2 - ‖b‖ ^ 2) - (a.re - b.re)| ≤ 7 * h / 10 := by
    rw [opposite_sq, opposite_sq, abs_le] at hy
    rw [abs_le] at hx
    simp only [abs_eq_max_neg, add_max, max_le_iff]
    grind
  have he : |a.im - b.im| * (7 / 5) ≤
      |(‖a‖ ^ 2 - ‖b‖ ^ 2) - (a.re - b.re)| + |a.re - b.re| * (3 / 100) := by
    apply (mul_le_mul_of_nonneg_left hi (abs_nonneg (a.im - b.im))).trans
    rw [← abs_mul, show (a.im - b.im) * (a.im + b.im) =
        ((‖a‖ ^ 2 - ‖b‖ ^ 2) - (a.re - b.re)) - (a.re - b.re) * (a.re + b.re - 1) by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  linarith [abs_nonneg (a.im - b.im), abs_nonneg ((‖a‖ ^ 2 - ‖b‖ ^ 2) - (a.re - b.re)),
    abs_nonneg (a.re - b.re)]


/-- At intermediate precision one reads the side and the two incident large-stay flags. -/
theorem dist_le_iff_largeStay (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) :
    dist (z j) (w j) ≤ ε ↔ upper p j = upper q j ∧
      largeStay (mark p (j - 1)) = largeStay (mark q (j - 1)) ∧
      largeStay (mark p j) = largeStay (mark q j) := by
  have hs' : h ≤ 1 / 100 := by linarith
  have rad (k : ℤ) : |‖z k‖ ^ 2 - ‖w k‖ ^ 2| =
      h * |coord h (z k) - coord h (w k)| := by
    rw [coord_sq hh, coord_sq hh, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hh]
  constructor
  · intro hd
    have he := upper_of_dist_lt hh hs' hz hw hr ht j (hd.trans_lt (by linarith))
    have aux (k : ℤ) (hk : k = j - 1 ∨ k = j) (ha : |‖z k‖ - ‖w k‖| ≤ ε) :
        largeStay (mark p k) = largeStay (mark q k) := by
      by_contra hne
      have hb := mul_le_mul_of_nonneg_left ((coord_gap hh hs hz hw hr ht j k he hk).2 hne) hh.le
      rw [← rad, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        at hb
      have hc : ‖z k‖ + ‖w k‖ ≤ 21 / 10 := by
        have hx := (hz.patch hh hs' k).1.2
        have hy := (hw.patch hh hs' k).1.2
        unfold Horseshoe.b at hx hy
        linarith
      linarith [mul_le_mul hc ha (abs_nonneg _) (by norm_num)]
    refine ⟨he, aux _ (.inl rfl) ?_, aux _ (.inr rfl) ?_⟩
    · rw [← hz.prev, ← hw.prev]
      apply (abs_norm_sub_norm_le _ _).trans
      rwa [← dist_eq_norm, dist_sub_left]
    · exact (abs_norm_sub_norm_le _ _).trans (by rwa [← dist_eq_norm])
  · rintro ⟨he, hi, ho⟩
    have aux (k : ℤ) (hk : k = j - 1 ∨ k = j)
        (ha : largeStay (mark p k) = largeStay (mark q k)) :
        |‖z k‖ ^ 2 - ‖w k‖ ^ 2| ≤ 7 * h / 10 := by
      rw [rad]
      linarith [mul_le_mul_of_nonneg_left ((coord_gap hh hs hz hw hr ht j k he hk).1 ha) hh.le]
    have near {r : Itinerary} {v : ℤ → ℂ} (hv : Orbit h v) (hd : Reads h r v) :
        |(v j).re - 1 / 2| ≤ 12 * h ∧
        |(v j).im - (r.val j).1 * Real.sqrt 3 / 2| ≤ 12 * h := by
      have a := dist_reference hh hs' hv hd j
      rw [dist_eq_norm] at a
      exact ⟨(Complex.abs_re_le_norm _).trans a, (Complex.abs_im_le_norm _).trans a⟩
    obtain ⟨ha, hb⟩ := near hz hr
    obtain ⟨hc, hd⟩ := near hw ht
    rw [abs_le] at ha hb hc hd
    apply le_trans _ hl
    refine small_dist ?_ ?_ (aux _ (.inr rfl) ho) ?_
    · rw [abs_le]
      constructor <;> linarith
    · rw [sign_of_upper, he] at hb
      rw [sign_of_upper] at hd
      have : 3 / 2 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      cases e : upper q j <;> simp [e] at hb hd
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    · rw [hz.prev, hw.prev]
      exact aux _ (.inl rfl) hi

end

end TDCSG.Smoothing.Horseshoe.Rim
