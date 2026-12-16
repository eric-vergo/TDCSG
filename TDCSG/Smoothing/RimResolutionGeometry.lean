/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimTraceEntropy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Physical distances on the two-sided logistic rim
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h ε d : ℝ} {n m : ℕ} {z w : ℤ → ℂ} {p q : Itinerary}

private theorem side_gap (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hr : Reads h p z) (j : ℤ) :
    if upper p j then 7 / 10 < (z j).im else (z j).im < -(7 / 10) := by
  have h₁ := (hr j).1
  have h₂ := lt_abs.mp (im_gap (hz.patch hh hs j))
  rw [sign_of_upper] at h₁
  split <;> rename_i e <;> simp [e] at h₁ <;> rcases h₂ with a | a <;> linarith

theorem upper_of_dist_lt (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hd : dist (z j) (w j) < 7 / 5) : upper p j = upper q j := by
  rw [dist_eq_norm] at hd
  have hi := (Complex.abs_im_le_norm _).trans_lt hd
  rw [Complex.sub_im, abs_lt] at hi
  have hp := side_gap hh hs hz hr j
  have hq := side_gap hh hs hw ht j
  cases ep : upper p j <;> cases eq : upper q j <;> first | rfl |
    (simp [ep, eq] at hp hq; linarith)

private theorem patch_dist {a b : ℂ} (ha : a ∈ patch) (hb : b ∈ patch)
    (hi : 7 / 5 ≤ |a.im + b.im|) (hx : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ d)
    (hy : |‖1 - a‖ ^ 2 - ‖1 - b‖ ^ 2| ≤ d) : dist a b ≤ 4 * d := by
  have hd := (abs_nonneg _).trans hx
  have hr : |a.re - b.re| ≤ d := by
    rw [opposite_sq, opposite_sq, abs_le] at hy
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have hb' : |a.re + b.re| ≤ 21 / 10 := by
    apply (abs_add_le _ _).trans
    exact (add_le_add ((Complex.abs_re_le_norm a).trans ha.1.2)
      ((Complex.abs_re_le_norm b).trans hb.1.2)).trans (by norm_num [Horseshoe.b])
  have hu : |a.re ^ 2 - b.re ^ 2| ≤ d * (21 / 10) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul hr hb' (abs_nonneg _) hd
  have hi' : |a.im ^ 2 - b.im ^ 2| ≤ d + d * (21 / 10) := by
    rw [show a.im ^ 2 - b.im ^ 2 = (‖a‖ ^ 2 - ‖b‖ ^ 2) - (a.re ^ 2 - b.re ^ 2) by
      simp only [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (abs_sub _ _).trans (add_le_add hx hu)
  rw [sq_sub_sq, abs_mul] at hi'
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  linarith [mul_le_mul_of_nonneg_right hi (abs_nonneg (a.im - b.im))]

theorem dist_of_upper_eq (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hu : upper p j = upper q j)
    (hx : |coord h (z j) - coord h (w j)| ≤ d)
    (hy : |coord h (z (j - 1)) - coord h (w (j - 1))| ≤ d) :
    dist (z j) (w j) ≤ 4 * (h * d) := by
  have aux {a b : ℂ} (hd : |coord h a - coord h b| ≤ d) :
      |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ h * d := by
    rw [coord_sq hh, coord_sq hh, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hd hh.le
  refine patch_dist (hz.patch hh hs j) (hw.patch hh hs j) ?_ (aux hx) ?_
  · have hp := side_gap hh hs hz hr j
    have hq := side_gap hh hs hw ht j
    rw [hu] at hp
    split at hp <;> rename_i e <;> simp [e] at hq
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [hz.prev, hw.prev]
    exact aux hy

theorem dist_same_side (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hu : upper p j = upper q j) : dist (z j) (w j) ≤ 24 * h := by
  have aux (k : ℤ) : |coord h (z k) - coord h (w k)| ≤ 6 :=
    (abs_sub _ _).trans ((add_le_add (hz.1 k) (hw.1 k)).trans (by norm_num))
  linarith [dist_of_upper_eq hh hs hz hw hr ht j hu (aux j) (aux (j - 1))]

/-- The predicted turn from either endpoint sign and the mark, at zero width. -/
def level (s : ℝ) : Option Bool → ℝ
  | none => 1
  | some true => 1 - s / 3
  | some false => 1 + 2 * s / 3

private theorem edge_level (p : Itinerary) (j : ℤ) :
    let u := ((p.val j).2 : ℝ) - ((p.val j).1 / 6 + (p.val (j + 1)).1 / 6)
    level (p.val j).1 (mark p j) = u ∧ level (p.val (j + 1)).1 (mark p j) = u := by
  rcases p.property j with ⟨a, b, c | c⟩ | ⟨a, b, c | c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    norm_num [mark, a, b, c, level]

private theorem angle_error {x y : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hx : |x| ≤ 3) (hy : |y| ≤ 3) : |angle h x y - 1 / 6| ≤ 25 * h / 24 := by
  have bound (a : ℝ) (ha : |a| ≤ 3) : |100 * h * a| ≤ 300 * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 100 * h)]
    nlinarith
  have hb (a : ℝ) (ha : |a| ≤ 3) : |100 * h * a| ≤ 3 := (bound a ha).trans (by linarith)
  have he := angle_close (h := 1 / 100) (by norm_num) le_rfl (hb x hx) (hb y hy)
    (u := 0) (v := 0) (by norm_num) (by norm_num) (d := 300 * h)
    (by simpa using bound x hx) (by simpa using bound y hy)
  have e : angle (1 / 100) 0 0 = 1 / 6 := by
    simp only [angle, cosine, radius, sub_zero, mul_zero, add_zero, Real.sqrt_one, mul_one]
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp
    ring
  have e' : angle (1 / 100) (100 * h * x) (100 * h * y) = angle h x y := by
    unfold angle cosine radius
    rw [show 1 / 100 * (100 * h * x) = h * x by ring,
      show 1 / 100 * (100 * h * x - 100 * h * y) = h * (x - y) by ring]
  rw [e, e'] at he
  linarith

theorem turn_level (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hr : Reads h p z) (j : ℤ) :
    |turn (coord h (z j)) - level (p.val j).1 (mark p j)| ≤ 25 * h / 12 ∧
    |turn (coord h (z j)) - level (p.val (j + 1)).1 (mark p j)| ≤ 25 * h / 12 := by
  let x := coord h ∘ z
  have hb (i k : ℤ) :
      |(p.val i).1 * angle h (x j) (x k) - (p.val i).1 / 6| ≤ 25 * h / 24 := by
    rw [show (p.val i).1 / 6 = (p.val i).1 * (1 / 6) by ring, ← mul_sub, abs_mul,
      (p.property i).abs_sign, one_mul]
    exact angle_error hh hs (hz.1 j) (hz.1 k)
  rw [(edge_level p j).1, (edge_level p j).2, and_self, (hr j).2, target, abs_le]
  have h₁ := abs_le.mp (hb j (j - 1))
  have h₂ := abs_le.mp (hb (j + 1) (j + 1))
  unfold x at h₁ h₂
  constructor <;> linarith

private theorem turn_lipschitz (x y : ℝ) : |turn x - turn y| ≤ 1 / 2 * |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (x - y)]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ (0 * (1 + Real.exp t) - 2 * Real.exp t) / (1 + Real.exp t) ^ 2)
    ?_ ?_ (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x)
  · intro t _
    exact ((hasDerivAt_const t (2 : ℝ)).div ((Real.hasDerivAt_exp t).const_add 1)
      (by dsimp; positivity)).hasDerivWithinAt
  · intro t _
    rw [Real.norm_eq_abs, abs_div, zero_mul, zero_sub, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.exp t), abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp t - 1)]

private theorem mark_of_close {x y : ℝ} {c d : Option Bool} {s : ℝ} (hs : h ≤ 1 / 100)
    (hsig : |s| = 1) (hx : |turn x - level s c| ≤ 25 * h / 12)
    (hy : |turn y - level s d| ≤ 25 * h / 12) (hd : |x - y| < 11 / 20) : c = d := by
  have he : |level s c - level s d| < 1 / 3 := by
    rw [abs_lt]
    rw [abs_le] at hx hy
    have hxy := abs_le.mp (turn_lipschitz x y)
    constructor <;> linarith
  rcases (abs_eq (by norm_num)).mp hsig with rfl | rfl <;>
    rcases c with _ | (_ | _) <;> rcases d with _ | (_ | _) <;> first | rfl | norm_num [level] at he

private theorem coord_of_close {a b : ℂ} (hh : 0 < h)
    (ha : ‖a‖ ≤ Horseshoe.b) (hb : ‖b‖ ≤ Horseshoe.b)
    (hd : dist a b < h / 4) : |coord h a - coord h b| < 11 / 20 := by
  rw [dist_eq_norm] at hd
  have he : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (21 / 10) * (h / 4) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    unfold Horseshoe.b at ha hb
    exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans hd.le)
      (abs_nonneg _) (by norm_num)
  rw [coord_sq hh, coord_sq hh, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hh] at he
  exact (mul_lt_mul_iff_right₀ hh).mp (by linarith)

/-- The physical point resolves both incident marks uniformly in width. -/
theorem read_of_dist_lt (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hd : dist (z j) (w j) < h / 4) :
    upper p j = upper q j ∧ mark p (j - 1) = mark q (j - 1) ∧ mark p j = mark q j := by
  have hu := upper_of_dist_lt hh hs hz hw hr ht j (hd.trans_le (by linarith))
  have he : (q.val j).1 = (p.val j).1 := by rw [sign_of_upper, sign_of_upper p, hu]
  refine ⟨hu, ?_, ?_⟩
  · have hd' : dist (1 - z j) (1 - w j) < h / 4 := by
      rwa [dist_sub_left]
    have h₁ := (turn_level hh hs hz hr (j - 1)).2
    have h₂ := (turn_level hh hs hw ht (j - 1)).2
    rw [sub_add_cancel] at h₁ h₂
    rw [he] at h₂
    apply mark_of_close hs (p.property j).abs_sign h₁ h₂
    have hk := coord_of_close hh (by rw [hz.prev]; exact (hz.patch hh hs _).1.2)
      (by rw [hw.prev]; exact (hw.patch hh hs _).1.2) hd'
    simpa only [coord, hz.prev, hw.prev] using hk
  · have h₂ := (turn_level hh hs hw ht j).1
    rw [he] at h₂
    exact mark_of_close hs (p.property j).abs_sign (turn_level hh hs hz hr j).1 h₂
      (coord_of_close hh (hz.patch hh hs j).1.2 (hw.patch hh hs j).1.2 hd)

private theorem coord_of_level {a : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hx : |turn (coord h (z j)) - a| ≤ 25 * h / 12)
    (hy : |turn (coord h (w j)) - a| ≤ 25 * h / 12) :
    |coord h (z j) - coord h (w j)| ≤ 100 * h / 3 := by
  have hb := target_mem hh hs p.property hz.1 j
  have hc := target_mem hh hs q.property hw.1 j
  rw [← (hr j).2] at hb
  rw [← (ht j).2] at hc
  have he := inverse_close hb hc
  rw [inverse_turn, inverse_turn] at he
  rw [abs_le] at hx hy
  apply he.trans
  have : |turn (coord h (z j)) - turn (coord h (w j))| ≤ 25 * h / 6 :=
    abs_le.mpr (by constructor <;> linarith)
  linarith

/-- Each sign and incident mark pair cuts out a cluster of quadratic diameter. -/
theorem dist_same_read (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hw : Orbit h w) (hr : Reads h p z) (ht : Reads h q w)
    (j : ℤ) (hu : upper p j = upper q j)
    (hi : mark p (j - 1) = mark q (j - 1)) (ho : mark p j = mark q j) :
    dist (z j) (w j) ≤ 134 * h ^ 2 := by
  have he : (q.val j).1 = (p.val j).1 := by rw [sign_of_upper, sign_of_upper p, hu]
  have h₁ := (turn_level hh hs hw ht j).1
  rw [he, ← ho] at h₁
  have h₂ := (turn_level hh hs hw ht (j - 1)).2
  rw [sub_add_cancel, he, ← hi] at h₂
  have hx := coord_of_level hh hs hz hw hr ht j (turn_level hh hs hz hr j).1 h₁
  have hy := coord_of_level hh hs hz hw hr ht (j - 1)
    (turn_level hh hs hz hr (j - 1)).2 (by simpa using h₂)
  nlinarith [dist_of_upper_eq hh hs hz hw hr ht j hu hx hy]

/-- Uniform localization at one of the two unit-circle intersections. -/
theorem dist_reference (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hz : Orbit h z) (hr : Reads h p z) (j : ℤ) :
    dist (z j) (⟨1 / 2, (p.val j).1 * Real.sqrt 3 / 2⟩ : ℂ) ≤ 12 * h := by
  let a : ℂ := ⟨1 / 2, (p.val j).1 * Real.sqrt 3 / 2⟩
  have ha : ‖a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [a]
    rcases (abs_eq (by norm_num)).mp (p.property j).abs_sign with e | e <;>
      rw [e] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hb : ‖1 - a‖ ^ 2 = 1 := by rw [opposite_sq, ha]; norm_num [a]
  have hc : a ∈ patch := by
    have h₁ : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
    have h₂ : ‖1 - a‖ = 1 := by nlinarith [norm_nonneg (1 - a)]
    unfold patch
    rw [Set.mem_ofPred_eq, norm_sub_rev, h₁, h₂]
    norm_num [Horseshoe.a, Horseshoe.b]
  have bound (i : ℤ) : |‖z i‖ ^ 2 - 1| ≤ 3 * h := by
    rw [coord_sq hh, add_sub_cancel_left, abs_mul, abs_of_pos hh, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.1 i) hh.le
  rw [show 12 * h = 4 * (3 * h) by ring]
  refine patch_dist (hz.patch hh hs j) hc ?_ (by rw [ha]; exact bound _) ?_
  · have hi := side_gap hh hs hz hr j
    have hl : 7 / 5 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    dsimp [a]
    rw [sign_of_upper]
    split at hi <;> rename_i e <;> simp only [e, ite_true, Bool.false_eq_true, ite_false]
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [hz.prev, hb]
    exact bound _

end

end TDCSG.Smoothing.Horseshoe.Rim
