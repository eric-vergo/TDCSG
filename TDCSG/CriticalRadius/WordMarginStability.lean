/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.WordMarginBasic

/-!
# Simultaneous stability of all bounded physical words

Move the seed and both radii. Each prefix of a bounded signed word stays
on the same strict side of both rims. Distinct endpoints remain distinct,
even though coincident endpoints can separate. Words requiring every
letter to be active have an explicit cost margin as well.
-/

@[expose] public section

open Equiv Metric TDCSG.Continuation

namespace TDCSG.CriticalRadius.WordMargin

open ProjectionHeight

variable {m n P Q U V L : ℕ} {r s r' s' H : ℝ} {x y : ℂ} {w u v : List Letter}

private theorem inactive {l : Letter} (n : ℕ) (h : r < dist x l.center) :
    l.perm n r x = x := by
  have hf : diskPerm n l.center r x = x :=
    diskRotation_of_notMem (mt mem_closedBall.mp h.not_ge)
  cases l <;> first | exact hf | exact Perm.inv_eq_iff_eq.mpr hf.symm

/-- The height part of `word_bounds` extends to seeds outside the bounding disk,
where every letter fixes the seed. -/
theorem word_size (hn : 3 ≤ m.lcm n) (hx : CyclotomicSize (m.lcm n) H x)
    (hw : w.length ≤ L) : CyclotomicSize (m.lcm n) (H + 2 * L) (word m n r s w x) := by
  by_cases h : ‖x‖ ≤ max r s + 1
  · exact (word_bounds (by omega) w hx h).1.mono (by gcongr)
  have he : word m n r s w x = x := by
    clear hw
    induction w with
    | nil => rfl
    | cons l w ih =>
      have hs : side r s l ≤ max r s := by
        cases l <;> first | exact le_max_left _ _ | exact le_max_right _ _
      have hd : side r s l < dist x l.center := by
        have := dist_triangle x l.center 0
        rw [dist_zero_right, dist_zero_right] at this
        linarith [(center_size 1 l).norm_le]
      rw [word, inactive _ hd, ih]
  rw [he]
  exact hx.mono (le_add_of_nonneg_right (by positivity))

theorem word_append_singleton (m n : ℕ) (r s : ℝ) (w : List Letter) (l : Letter) (x : ℂ) :
    word m n r s (w ++ [l]) x = l.perm (side m n l) (side r s l) (word m n r s w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih => exact ih _

private theorem same_side {d d' R R' : ℝ}
    (h : |d - d'| + |R' - R| < |d - R|) :
    d < R ∧ d' < R' ∨ R < d ∧ R' < d' := by
  rcases le_total d R with hd | hd
  · rw [abs_of_nonpos (sub_nonpos.mpr hd)] at h
    left
    constructor
    · linarith [abs_nonneg (d - d'), abs_nonneg (R' - R)]
    · linarith [neg_le_abs (d - d'), neg_le_abs (R' - R)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hd)] at h
    right
    constructor
    · linarith [abs_nonneg (d - d'), abs_nonneg (R' - R)]
    · linarith [le_abs_self (d - d'), le_abs_self (R' - R)]

/-- The original and perturbed prefix images stay the initial distance apart.
The next test is strictly inside in both runs or strictly outside in both. -/
theorem stable (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : dist x y + max |r' - r| |s' - s| <
      min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s)) (hw : w.length ≤ L) :
    dist (word m n r s w x) (word m n r' s' w y) = dist x y ∧
    ∀ l : Letter,
      (dist (word m n r s w x) l.center < side r s l ∧
        dist (word m n r' s' w y) l.center < side r' s' l) ∨
      (side r s l < dist (word m n r s w x) l.center ∧
        side r' s' l < dist (word m n r' s' w y) l.center) := by
  have post (v : List Letter) (hv : v.length ≤ L)
      (hd : dist (word m n r s v x) (word m n r' s' v y) = dist x y) (l : Letter) :
      (dist (word m n r s v x) l.center < side r s l ∧
        dist (word m n r' s' v y) l.center < side r' s' l) ∨
      (side r s l < dist (word m n r s v x) l.center ∧
        side r' s' l < dist (word m n r' s' v y) l.center) := by
    apply same_side
    refine lt_of_le_of_lt (add_le_add ((abs_dist_sub_le _ _ _).trans hd.le) ?_)
      (hmove.trans_le ?_)
    · cases l <;> first | exact le_max_left _ _ | exact le_max_right _ _
    · have hz := word_size (r := r) (s := s) hn hx hv
      cases l <;> first
        | exact min_le_of_left_le (test_gap hn hr hz _)
        | exact min_le_of_right_le (test_gap hn hs hz _)
  suffices hd : dist (word m n r s w x) (word m n r' s' w y) = dist x y from
    ⟨hd, post w hw hd⟩
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton v l ih =>
    have hv : v.length ≤ L := by simp at hw; omega
    rw [word_append_singleton, word_append_singleton]
    rcases post v hv (ih hv) l with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Letter.perm_apply_of_mem (mem_closedBall.mpr ha.le),
        Letter.perm_apply_of_mem (mem_closedBall.mpr hb.le)]
      exact ((disks (side m n l)).isometry l).dist_eq _ _ |>.trans (ih hv)
    · rw [inactive _ ha, inactive _ hb, ih hv]

/-- Common reference radius. A closed decision there agrees with either rim
convention at the perturbed parameters. -/
theorem stable_common (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : dist x y + max |r' - r| |s' - r| < gap (m.lcm n) P Q L H r)
    (hw : w.length ≤ L) :
    dist (word m n r r w x) (word m n r' s' w y) = dist x y ∧
    ∀ l : Letter, (dist (word m n r r w x) l.center ≤ r ↔
      dist (word m n r' s' w y) l.center < side r' s' l) := by
  obtain ⟨hd, h⟩ := stable hn hr hr hx (lt_min hmove hmove) hw
  refine ⟨hd, fun l ↦ ?_⟩
  have hl := h l
  rw [show side r r l = r by cases l <;> rfl] at hl
  rcases hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact iff_of_true ha.le hb
  · exact iff_of_false ha.not_ge hb.not_gt

/-- With the same seed the endpoints themselves agree, including skipped letters. -/
theorem word_eq (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : max |r' - r| |s' - s| <
      min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s)) (hw : w.length ≤ L) :
    word m n r s w x = word m n r' s' w x := by
  have hd := (stable (y := x) (r' := r') (s' := s') (L := L) hn hr hs hx
    (by simpa using hmove) hw).1
  rwa [dist_self, dist_eq_zero] at hd

/-- Different outputs cannot merge in the perturbed experiment. -/
theorem word_ne (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : dist x y + max |r' - r| |s' - s| <
      min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s))
    (hu : u.length ≤ L) (hv : v.length ≤ L) (hne : word m n r s u x ≠ word m n r s v x) :
    word m n r' s' u y ≠ word m n r' s' v y := by
  intro he
  have hsep := two_gap_le_dist hn hr (word_size hn hx hu) (word_size hn hx hv) hne
  have ht := dist_triangle_right (word m n r s u x) (word m n r s v x) (word m n r' s' u y)
  rw [(stable hn hr hs hx hmove hu).1, he, (stable hn hr hs hx hmove hv).1] at ht
  have hmax : 0 ≤ max |r' - r| |s' - s| := le_max_of_le_left (abs_nonneg _)
  linarith only [hsep, ht, hmax, (lt_min_iff.mp hmove).1]

private theorem glob_size (hn : 3 ≤ n) (hx : CyclotomicSize n H x) (l : Letter) :
    CyclotomicSize n (H + 2) (l.glob n x) := by
  let d := dist x l.center
  have hz := word_size (m := n) (n := n) (H := H) (x := x) (r := d) (s := d)
    (w := [l]) (L := 1) (by simpa using hn) (by simpa using hx) le_rfl
  have hmem : x ∈ closedBall l.center d := mem_closedBall.mpr le_rfl
  have he : word n n d d [l] x = l.glob n x := by
    rw [word_eq_applyWord, applyWord, Letter.perm_apply_of_mem hmem, applyWord]
  simpa [he] using hz

/-- The cost gap works even for words rejected at the given radius. -/
theorem wordCost_gap (hn : 3 ≤ n) (hr : Radius n P Q r) (hx : CyclotomicSize n H x)
    (hw : w.length ≤ L) : gap n P Q L H r ≤ |wordCost n w x - r| := by
  have hh := hx.nonneg
  suffices ∀ (v : List Letter) (z : ℂ) (D : ℝ), CyclotomicSize n D z →
      D + 2 * v.length ≤ H + 2 * L → gap n P Q L H r ≤ |wordCost n v z - r| from
    this w x H hx (by gcongr)
  intro v
  induction v with
  | nil =>
    intro z D hz hd
    simpa [abs_of_nonneg hr.nonneg] using gap_le_radius hn hr hh L
  | cons l v ih =>
    intro z D hz hd
    rw [wordCost_cons]
    rw [List.length_cons, Nat.cast_succ] at hd
    rcases le_total (dist z l.center) (wordCost n v (l.glob n z)) with h | h
    · rw [max_eq_right h]
      exact ih _ _ (glob_size hn hz l) (by linarith)
    · rw [max_eq_left h]
      exact test_gap hn hr (hz.mono (by linarith [(Nat.cast_nonneg (α := ℝ) v.length)])) l

/-- Every valid spelling clears the rim by the same explicit amount, including
the empty spelling. -/
theorem wordCost_slack (hn : 3 ≤ n) (hr : Radius n P Q r) (hx : CyclotomicSize n H x)
    (hw : w.length ≤ L) (h : wordCost n w x ≤ r) :
    wordCost n w x + gap n P Q L H r ≤ r := by
  have hg := wordCost_gap hn hr hx hw
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hg
  linarith

end TDCSG.CriticalRadius.WordMargin

end
