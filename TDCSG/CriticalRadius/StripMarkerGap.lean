/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.LineContacts

/-!
# Separating opposite disk tests

Move the line away from the contact midpoint and increase the squared radius by
the squared displacement. The two disks still cannot both pass at any phase.
Both tests fail strictly on a neighborhood of the new bisector.
-/

@[expose] public section

open Filter
open scoped Topology

namespace TDCSG.CriticalRadius.StripMarker

/-- Both disks fail strictly near the bisector, and at least one fails strictly
at every phase. The parameter `s` is the squared radius. -/
def Gap (a b : ℂ) (y s : ℝ) : Prop :=
  (∀ u : ℝ, s < dist (linePoint u y) a ^ 2 ∨ s < dist (linePoint u y) b ^ 2) ∧
    ∀ᶠ u : ℝ in 𝓝 (bisectorRe a b y),
      s < dist (linePoint u y) a ^ 2 ∧ s < dist (linePoint u y) b ^ 2

private theorem normal_pos {A B C D d : ℝ} (ha : 0 < A) (hb : 0 < B)
    (he : A ^ 2 + C ^ 2 = B ^ 2 + D ^ 2) (hd : 0 < d * (C + D)) :
    0 < d * (B * C + A * D) := by
  have h : 0 < ((A + B) ^ 2 + (C - D) ^ 2) * (d * (C + D)) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos ha hb)) (sq_nonneg _)) hd
  apply pos_of_mul_pos_right _ (show 0 ≤ 2 * (A + B) by positivity)
  rw [show 2 * (A + B) * (d * (B * C + A * D)) =
      ((A + B) ^ 2 + (C - D) ^ 2) * (d * (C + D)) by
    linear_combination -d * (C - D) * he]
  exact h

private theorem gap_of_separated {a b : ℂ} {y s : ℝ} (hab : a.re ≠ b.re)
    (h : ∀ u : ℝ, s < dist (linePoint u y) a ^ 2 ∨ s < dist (linePoint u y) b ^ 2) :
    Gap a b y s := by
  refine ⟨h, ?_⟩
  have he := (dist_eq_iff_eq_bisectorRe (y := y) hab).2 rfl
  have ha := h (bisectorRe a b y)
  rw [← he, or_self] at ha
  have hb := ha
  rw [he] at hb
  have hc := (isometry_linePoint y).continuous
  exact ((isOpen_lt continuous_const ((hc.dist continuous_const).pow 2)).eventually_mem ha).and
    ((isOpen_lt continuous_const ((hc.dist continuous_const).pow 2)).eventually_mem hb)

/-- With opposite horizontal derivatives, the larger squared radius still gives
a gap for every positive step away from the midpoint. -/
theorem gap_of_opposing {x y r d t : ℝ} {a b : ℂ} (hax : a.re < x) (hxb : x < b.re)
    (ha : dist (linePoint x y) a = r) (hb : dist (linePoint x y) b = r)
    (hd : 0 < d * (a.im + b.im - 2 * y)) (ht : 0 < t) :
    Gap a b (y - t * d) (r ^ 2 + (t * d) ^ 2) := by
  have h₁ := congrArg (fun z : ℝ ↦ z ^ 2) ha
  have h₂ := congrArg (fun z : ℝ ↦ z ^ 2) hb
  rw [dist_linePoint_sq, sub_sq_comm y] at h₁
  rw [dist_linePoint_sq, sub_sq_comm y, sub_sq_comm x] at h₂
  have hn := normal_pos (sub_pos.mpr hax) (sub_pos.mpr hxb) (h₁.trans h₂.symm)
    (d := d) (by rwa [show a.im - y + (b.im - y) = a.im + b.im - 2 * y by ring])
  apply gap_of_separated (hax.trans hxb).ne
  intro u
  rw [dist_linePoint_sq, dist_linePoint_sq]
  by_contra! hf
  have h := add_pos_of_nonneg_of_pos
    (mul_nonneg (add_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hxb.le))
      (sq_nonneg (u - x))) (mul_pos (mul_pos zero_lt_two ht) hn)
  linarith only [h, mul_le_mul_of_nonneg_left hf.1 (sub_nonneg.mpr hxb.le),
    mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr hax.le),
    congrArg (fun z : ℝ ↦ (b.re - x) * z) h₁, congrArg (fun z : ℝ ↦ (x - a.re) * z) h₂]

/-- A transcendental radius gives one common direction for every opposing pair,
even for an infinite set of algebraic centers. -/
theorem exists_gap_direction {S : Set ℂ} {r : ℝ} (hS : ∀ a ∈ S, IsAlgebraic ℚ a)
    (hr : ¬ IsAlgebraic ℚ r) (y : ℝ) :
    ∃ d : ℝ, ∀ x : ℝ, ∀ a ∈ S, ∀ b ∈ S, a.re < x → x < b.re →
      dist (linePoint x y) a = r → dist (linePoint x y) b = r →
      d ≠ 0 ∧ ∀ t > 0, Gap a b (y - t * d) (r ^ 2 + (t * d) ^ 2) := by
  obtain ⟨d, h⟩ := exists_movable_of_not_isAlgebraic hS hr y
  refine ⟨d, fun x _ ha _ hb hax hxb h₁ h₂ ↦ ?_⟩
  have hd := h.opposing x ha hb hax hxb h₁ h₂
  exact ⟨left_ne_zero_of_mul hd.ne', fun _ ht ↦ gap_of_opposing hax hxb h₁ h₂ hd ht⟩

end TDCSG.CriticalRadius.StripMarker

end
