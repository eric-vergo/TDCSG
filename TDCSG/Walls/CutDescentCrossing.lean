/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossing finite chains in the internal plane

A horizontal and a vertical chain whose steps have length at most one
have two vertices at squared distance at most one half if each spans
the other's strip.
-/

namespace TDCSG.Walls.FiniteCut

open Complex Relation

private def bitValue (b : Bool) : ℤ := if b then 1 else 0

private def bitWeight (u v : Bool × Bool) : ℤ :=
  bitValue u.1 * (bitValue v.2 - bitValue u.2)

-- A nonzero circulation with no two-bit jump needs alternating sign changes.
private theorem square_bits :
    ∀ u v w z : Bool × Bool,
      (u.1 = v.1 ∨ u.2 = v.2) → (v.1 = w.1 ∨ v.2 = w.2) →
      (w.1 = z.1 ∨ w.2 = z.2) → (z.1 = u.1 ∨ z.2 = u.2) →
      bitWeight u v + bitWeight v w ≠ bitWeight u z + bitWeight z w →
      (u.1 ≠ v.1 ∧ v.2 ≠ w.2 ∧ w.1 ≠ z.1 ∧ z.2 ≠ u.2) ∨
      (u.2 ≠ v.2 ∧ v.1 ≠ w.1 ∧ w.2 ≠ z.2 ∧ z.1 ≠ u.1) := by
  decide

private noncomputable def signBit (x : ℝ) : Bool :=
  decide (0 ≤ x)

private noncomputable def quadrant (z : ℂ) : Bool × Bool :=
  (signBit z.re, signBit z.im)

private noncomputable def edgeWeight (z w : ℂ) : ℤ :=
  bitWeight (quadrant z) (quadrant w)

private theorem signBit_of_nonneg {x : ℝ} (h : 0 ≤ x) : signBit x = true := by
  simp [signBit, h]

private theorem signBit_of_neg {x : ℝ} (h : x < 0) : signBit x = false := by
  simp [signBit, h.not_ge]

private theorem mul_nonpos_of_signBit_ne {x y : ℝ} (h : signBit x ≠ signBit y) :
    x * y ≤ 0 := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · exact (h ((signBit_of_nonneg hx).trans (signBit_of_nonneg hy).symm)).elim
  · exact mul_nonpos_of_nonneg_of_nonpos hx hy.le
  · exact mul_nonpos_of_nonpos_of_nonneg hx.le hy
  · exact (h ((signBit_of_neg hx).trans (signBit_of_neg hy).symm)).elim

private theorem norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  ring

private theorem dot_pos {z w : ℂ} (hz : 1 / 2 < ‖z‖ ^ 2) (hw : 1 / 2 < ‖w‖ ^ 2)
    (hzw : ‖z - w‖ ≤ 1) : 0 < z.re * w.re + z.im * w.im := by
  have h := (sq_le_one_iff₀ (norm_nonneg _)).mpr hzw
  rw [norm_sq_coords, sub_re, sub_im] at h
  nlinarith only [hz, hw, h, norm_sq_coords z, norm_sq_coords w]

private theorem edge_same_bit {z w : ℂ} (h : 0 < z.re * w.re + z.im * w.im) :
    (quadrant z).1 = (quadrant w).1 ∨ (quadrant z).2 = (quadrant w).2 := by
  by_contra hn
  have hx : signBit z.re ≠ signBit w.re := fun he ↦ hn (Or.inl he)
  have hy : signBit z.im ≠ signBit w.im := fun he ↦ hn (Or.inr he)
  exact (add_nonpos (mul_nonpos_of_signBit_ne hx) (mul_nonpos_of_signBit_ne hy)).not_gt h

private theorem abs_lt_abs_of_nonpos_of_add_pos {x y : ℝ} (hx : x ≤ 0) (h : 0 < x + y) :
    |x| < |y| := by
  rw [abs_of_nonpos hx, abs_of_pos (by linarith only [hx, h] : 0 < y)]
  linarith only [h]

-- The four strict inequalities compare two reorderings of the same product.
private theorem alternating_impossible {u v w z : ℂ}
    (huv : |u.re * v.re| < |u.im * v.im|) (hvw : |v.im * w.im| < |v.re * w.re|)
    (hwz : |w.re * z.re| < |w.im * z.im|) (hzu : |z.im * u.im| < |z.re * u.re|) : False := by
  have h₁ := mul_lt_mul'' huv hvw (abs_nonneg _) (abs_nonneg _)
  have h₂ := mul_lt_mul'' hwz hzu (abs_nonneg _) (abs_nonneg _)
  have h := mul_lt_mul'' h₁ h₂ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  apply (ne_of_lt h)
  simp only [abs_mul]
  ring

private theorem square_weight {u v w z : ℂ}
    (hu : 1 / 2 < ‖u‖ ^ 2) (hv : 1 / 2 < ‖v‖ ^ 2) (hw : 1 / 2 < ‖w‖ ^ 2)
    (hz : 1 / 2 < ‖z‖ ^ 2)
    (huv : ‖u - v‖ ≤ 1) (hvw : ‖v - w‖ ≤ 1) (hwz : ‖w - z‖ ≤ 1) (hzu : ‖z - u‖ ≤ 1) :
    edgeWeight u v + edgeWeight v w = edgeWeight u z + edgeWeight z w := by
  by_contra h
  have h₁ := dot_pos hu hv huv
  have h₂ := dot_pos hv hw hvw
  have h₃ := dot_pos hw hz hwz
  have h₄ := dot_pos hz hu hzu
  rcases square_bits _ _ _ _ (edge_same_bit h₁) (edge_same_bit h₂)
      (edge_same_bit h₃) (edge_same_bit h₄) h with
    ⟨h₁₂, h₂₃, h₃₄, h₄₁⟩ | ⟨h₁₂, h₂₃, h₃₄, h₄₁⟩
  · exact alternating_impossible
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₁₂) h₁)
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₂₃) (by rwa [add_comm]))
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₃₄) h₃)
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₄₁) (by rwa [add_comm]))
  · exact alternating_impossible
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₂₃) h₂)
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₃₄) (by rwa [add_comm]))
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₄₁) h₄)
      (abs_lt_abs_of_nonpos_of_add_pos (mul_nonpos_of_signBit_ne h₁₂) (by rwa [add_comm]))

private theorem edge_weight_zero_of_im {u v : ℂ} (h : signBit u.im = signBit v.im) :
    edgeWeight u v = 0 := by
  simp [edgeWeight, bitWeight, quadrant, h]

/-- Two unit-step chains spanning each other's open strips have a pair of vertices at
squared distance at most one half. -/
public theorem crossing_sq {A B : Set ℂ} {a b c d : ℂ} (ha : a ∈ A) (hc : c ∈ B)
    (hA : ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) a b)
    (hB : ReflTransGen (fun p q : ℂ ↦ q ∈ B ∧ ‖q - p‖ ≤ 1) c d)
    (hV : ∀ p ∈ A, c.im < p.im ∧ p.im < d.im)
    (hH : ∀ q ∈ B, a.re < q.re ∧ q.re < b.re) :
    ∃ p ∈ A, ∃ q ∈ B, ‖p - q‖ ^ 2 ≤ 1 / 2 := by
  by_contra hn
  have hfar {p q : ℂ} (hp : p ∈ A) (hq : q ∈ B) : 1 / 2 < ‖p - q‖ ^ 2 :=
    lt_of_not_ge fun he ↦ hn ⟨p, hp, q, hq, he⟩
  have hleft {q q' : ℂ} (hq : q ∈ B) : edgeWeight (a - q) (a - q') = 0 := by
    have hs : signBit (a - q).re = false := signBit_of_neg (sub_neg.mpr (hH q hq).1)
    change bitValue (signBit (a - q).re) * _ = 0
    rw [hs, show bitValue false = 0 from rfl, zero_mul]
  let level (q : ℂ) : ℤ := bitValue (signBit (b - q).im)
  have hright {q q' : ℂ} (hq : q ∈ B) :
      edgeWeight (b - q) (b - q') = level q' - level q := by
    have hs : signBit (b - q).re = true :=
      signBit_of_nonneg (sub_nonneg.mpr (hH q hq).2.le)
    change bitValue (signBit (b - q).re) * (level q' - level q) = _
    rw [hs, show bitValue true = 1 from rfl, one_mul]
  -- Sum weights along the vertical chain at every horizontal vertex.
  -- Zero circulation gives the change of this sum along a horizontal edge.
  have hsum {q : ℂ} (h : ReflTransGen (fun p q : ℂ ↦ q ∈ B ∧ ‖q - p‖ ≤ 1) c q) :
      q ∈ B ∧ ∃ f : ℂ → ℤ, f a = 0 ∧ f b = level q - level c ∧
        ∀ p ∈ A, ∀ p' ∈ A, ‖p' - p‖ ≤ 1 →
          f p' - f p = edgeWeight (p - q) (p' - q) - edgeWeight (p - c) (p' - c) := by
    induction h with
    | refl =>
      exact ⟨hc, fun _ ↦ 0, rfl, by simp, fun _ _ _ _ _ ↦ by simp⟩
    | @tail q q' _ hstep ih =>
      obtain ⟨hq, f, hfa, hfb, hf⟩ := ih
      obtain ⟨hq', hqq'⟩ := hstep
      refine ⟨hq', fun p ↦ f p + edgeWeight (p - q) (p - q'), ?_, ?_, ?_⟩
      · simp [hfa, hleft hq]
      · change f b + edgeWeight (b - q) (b - q') = _
        rw [hfb, hright hq]
        abel
      · intro p hp p' hp' hpp'
        have hface := square_weight (hfar hp hq) (hfar hp' hq) (hfar hp' hq') (hfar hp hq')
          (by rwa [sub_sub_sub_cancel_right, norm_sub_rev])
          (by rwa [sub_sub_sub_cancel_left])
          (by rwa [sub_sub_sub_cancel_right])
          (by rwa [sub_sub_sub_cancel_left, norm_sub_rev])
        linarith only [hface, hf p hp p' hp' hpp']
  obtain ⟨_, f, hfa, hfb, hf⟩ := hsum hB
  have hbottom {p : ℂ} (hp : p ∈ A) : signBit (p - c).im = true :=
    signBit_of_nonneg (sub_nonneg.mpr (hV p hp).1.le)
  have htop {p : ℂ} (hp : p ∈ A) : signBit (p - d).im = false :=
    signBit_of_neg (sub_neg.mpr (hV p hp).2)
  have hconstant {p : ℂ} (h : ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) a p) :
      p ∈ A ∧ f p = f a := by
    induction h with
    | refl => exact ⟨ha, rfl⟩
    | @tail p p' _ hstep ih =>
      obtain ⟨hp', hpp'⟩ := hstep
      have hdiff := hf p ih.1 p' hp' hpp'
      rw [edge_weight_zero_of_im ((htop ih.1).trans (htop hp').symm),
        edge_weight_zero_of_im ((hbottom ih.1).trans (hbottom hp').symm), sub_self,
        sub_eq_zero] at hdiff
      exact ⟨hp', hdiff.trans ih.2⟩
  obtain ⟨hb, hfb'⟩ := hconstant hA
  have hlevel : level d - level c = -1 := by
    simp [level, htop hb, hbottom hb, bitValue, -sub_im]
  omega

/-- Two unit-step chains spanning each other's open strips have a pair of vertices at
distance at most one. -/
public theorem crossing {A B : Set ℂ} {a b c d : ℂ} (ha : a ∈ A) (hc : c ∈ B)
    (hA : ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) a b)
    (hB : ReflTransGen (fun p q : ℂ ↦ q ∈ B ∧ ‖q - p‖ ≤ 1) c d)
    (hV : ∀ p ∈ A, c.im < p.im ∧ p.im < d.im)
    (hH : ∀ q ∈ B, a.re < q.re ∧ q.re < b.re) :
    ∃ p ∈ A, ∃ q ∈ B, ‖p - q‖ ≤ 1 := by
  obtain ⟨p, hp, q, hq, h⟩ := crossing_sq ha hc hA hB hV hH
  exact ⟨p, hp, q, hq, (sq_le_one_iff₀ (norm_nonneg _)).mp (h.trans (by norm_num))⟩

end TDCSG.Walls.FiniteCut
