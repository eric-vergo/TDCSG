/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.EdgeTranscriptBasic
public import TDCSG.Walls.GoldenPairBasic
import all TDCSG.Walls.ZoomScale

/-!
# Word depth and disk records at radius five halves
-/

@[expose] public section

open Metric TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five.PricedEdge

open Label Scan

local notation "r₅" => (5 / 2 : ℝ)

/-- Rescaling the squared radius by four leaves an odd quadratic norm. -/
theorem odd_test_product (a : Label) :
    ∃ m : ℤ, (4 * ‖proj a‖ ^ 2 - 25) * (4 * ‖internal a‖ ^ 2 - 25) = (2 * m + 1 : ℤ) := by
  obtain ⟨A, B, hp, hi⟩ := normSq_conjugates a
  refine ⟨8 * A ^ 2 + 8 * A * B - 100 * A - 50 * B - 8 * B ^ 2 + 312, ?_⟩
  rw [hp, hi]
  push_cast
  linear_combination (4 * (A : ℝ) - 25) * (4 * (B : ℝ)) * Real.goldenRatio_add_goldenConj +
    (4 * (B : ℝ)) ^ 2 * Real.goldenRatio_mul_goldenConj

private theorem center_label (l : Letter) :
    ∃ b : Label, proj b = l.center ∧ ‖internal b‖ = 1 := by
  cases l
  · exact ⟨-basis 0, by simp [Letter.center, leftCenter], by simp [internal_neg, internal_basis]⟩
  · exact ⟨-basis 0, by simp [Letter.center, leftCenter], by simp [internal_neg, internal_basis]⟩
  · exact ⟨basis 0, by simp [Letter.center, rightCenter], by simp [internal_basis]⟩
  · exact ⟨basis 0, by simp [Letter.center, rightCenter], by simp [internal_basis]⟩

/-- A disk test from a site at signed depth at most `n` has an explicit radial gap. -/
theorem test_gap {n : ℕ} {x : ℂ} (hx : x ∈ depthImage r₅ n) (l : Letter) :
    1 ≤ 550 * ((n : ℝ) + 1) ^ 2 * |dist x l.center - r₅| := by
  obtain ⟨a, ⟨_, ha⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit _ _ hx)
  have hin := depthImage_internal_le hx
  rw [← ha, starInternal_proj] at hin
  obtain ⟨b, hb, hb'⟩ := center_label l
  let v := a - b
  have hv : ‖proj v‖ = dist x l.center := by rw [dist_eq_norm, map_sub, ha, hb]
  have hlong : longChord ≤ 2 := by
    nlinarith [longChord_sq, Real.goldenRatio_lt_two, longChord_pos]
  have hvi : ‖internal v‖ ≤ 2 * (n : ℝ) + 1 := by
    rw [internal_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      (hin.trans (mul_le_mul_of_nonneg_right hlong (Nat.cast_nonneg _))) hb'.le)
  have hbound : |4 * ‖internal v‖ ^ 2 - 25| ≤ 25 * ((n : ℝ) + 1) ^ 2 := by
    have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hsq := sq_le_sq₀ (norm_nonneg (internal v)) (by positivity) |>.2 hvi
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [one_le_pow₀ (n := 2) hn, sq_nonneg ‖internal v‖]
    · nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hn : 1 ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  by_cases hd : dist x l.center ≤ 3
  · obtain ⟨m, hm⟩ := odd_test_product v
    rw [← hv] at hd
    rw [← hv]
    have hodd : (1 : ℤ) ≤ |2 * m + 1| := by
      rcases le_or_gt 0 (2 * m + 1) with h | h
      · rw [abs_of_nonneg h]
        omega
      · rw [abs_of_neg h]
        omega
    have hprod : 1 ≤ |(4 * ‖proj v‖ ^ 2 - 25) * (4 * ‖internal v‖ ^ 2 - 25)| := by
      rw [hm, ← Int.cast_abs]
      exact_mod_cast hodd
    have hfactor : 4 * ‖proj v‖ ^ 2 - 25 = (4 * (‖proj v‖ + r₅)) * (‖proj v‖ - r₅) := by ring
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (by positivity)] at hprod
    calc
      1 ≤ _ := hprod
      _ ≤ 22 * |‖proj v‖ - r₅| * (25 * ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hbound
          (abs_nonneg _) (by positivity)
      _ = 550 * ((n : ℝ) + 1) ^ 2 * |‖proj v‖ - r₅| := by ring
  · have hfar : 1 / 2 ≤ |dist x l.center - r₅| := by linarith [le_abs_self (dist x l.center - r₅)]
    calc
      1 ≤ 550 * 1 * (1 / 2 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hfar (by positivity)
        (by positivity)

/-- Every seed within the inverse-square radius has the same bounded record,
including the bits of letters that idle. -/
theorem same_of_depthImage {L N : ℕ} {x y : ℂ} (hx : x ∈ depthImage r₅ L)
    (hnear : 550 * ((L : ℝ) + N + 1) ^ 2 * dist x y < 1) :
    Same 5 r₅ N x y := by
  intro w hw
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w l ih =>
    have hw' : w.length ≤ N := by simp only [List.length_append, List.length_singleton] at hw; omega
    have hprefix : applyWord 5 r₅ w x ∈ depthImage r₅ (L + N) := by
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u ++ w, by simpa only [List.length_append] using Nat.add_le_add hu hw',
        applyWord_append ..⟩
    have hg := test_gap hprefix l
    push_cast at hg
    have hfactor : 0 < 550 * ((L : ℝ) + N + 1) ^ 2 := by positivity
    have hsep : dist x y < |dist (applyWord 5 r₅ w x) l.center - r₅| := by
      exact lt_of_mul_lt_mul_left (hnear.trans_le hg) hfactor.le
    have hd := (abs_dist_sub_le (applyWord 5 r₅ w x) (applyWord 5 r₅ w y) l.center).trans_lt
      ((Scan.dist_eq (ih hw')).symm ▸ hsep)
    rw [bits_append, bits_append, ih hw']
    apply congrArg (bits 5 r₅ w y ++ ·)
    refine bits_cons_eq.mpr ⟨?_, rfl⟩
    rw [mem_closedBall, mem_closedBall]
    rcases le_or_gt (dist (applyWord 5 r₅ w x) l.center) r₅ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
      exact iff_of_true h (by linarith [(abs_lt.mp hd).1])
    · rw [abs_of_pos (sub_pos.mpr h)] at hd
      exact iff_of_false h.not_ge (by linarith [(abs_lt.mp hd).2])

/-- Distinct zero-orbit sites with supplied routes have inverse-linear separation,
at any common radius. -/
theorem endpoint_separation {r : ℝ} {L M : ℕ} {x y : ℂ} (hx : x ∈ depthImage r L)
    (hy : y ∈ depthImage r M) (hne : x ≠ y) :
    1 ≤ longChord * ((L : ℝ) + M) * dist x y := by
  obtain ⟨a, ⟨_, ha⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit _ _ hx)
  obtain ⟨b, ⟨_, hb⟩, -⟩ := orbit_zero_lift (depthImage_subset_orbit _ _ hy)
  have hi := depthImage_internal_le hx
  have hj := depthImage_internal_le hy
  rw [← ha, starInternal_proj] at hi
  rw [← hb, starInternal_proj] at hj
  have hproj : proj (a - b) = x - y := by rw [map_sub, ha, hb]
  have hsmall : ‖internal (a - b)‖ ≤ longChord * ((L : ℝ) + M) := by
    rw [internal_sub, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hi hj)
  have h := GoldenPair.norm_product (a := a - b) (by rw [hproj]; exact sub_ne_zero.mpr hne)
  rw [hproj, ← dist_eq_norm, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hsmall dist_nonneg)

/-- Every site in the zero orbit is reached at a finite signed depth. -/
theorem exists_depth {r : ℝ} {x : ℂ} (hx : x ∈ orbit 5 5 r r 0) :
    ∃ L : ℕ, x ∈ depthImage r L := by
  obtain ⟨g, hg, he⟩ := hx
  obtain ⟨w, hw⟩ := exists_applyWord_eq hg
  exact ⟨w.length, w, le_rfl, (hw 0).trans he⟩

open Classical in
/-- Least signed length from zero in the closed common-radius action. -/
noncomputable def zeroCost {r : ℝ} {x : ℂ} (hx : x ∈ orbit 5 5 r r 0) : ℕ :=
  Nat.find (exists_depth hx)

open Classical in
theorem mem_depthImage_zeroCost {r : ℝ} {x : ℂ} (hx : x ∈ orbit 5 5 r r 0) :
    x ∈ depthImage r (zeroCost hx) :=
  Nat.find_spec (exists_depth hx)

open Classical in
theorem zeroCost_le {r : ℝ} {x : ℂ} {L : ℕ} (hx : x ∈ orbit 5 5 r r 0)
    (hL : x ∈ depthImage r L) : zeroCost hx ≤ L :=
  Nat.find_min' (exists_depth hx) hL

/-- A measured bit discrepancy has an inverse-square depth lower bound. -/
theorem depth_of_not_same {L N : ℕ} {x y : ℂ} (hx : x ∈ depthImage r₅ L)
    (hne : ¬ Same 5 r₅ N x y) :
    1 ≤ 550 * ((L : ℝ) + N + 1) ^ 2 * dist x y :=
  le_of_not_gt fun h ↦ hne (same_of_depthImage hx h)

end TDCSG.Five.PricedEdge

end
