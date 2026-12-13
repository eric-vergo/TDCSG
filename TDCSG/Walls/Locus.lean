/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Orbit
import TDCSG.Walls.BranchSingle
import TDCSG.Walls.Escape
import TDCSG.Walls.Branch

/-!
# The discontinuity locus of the exterior action

Outside the open lens, every unrestricted test circle contributes to the locus.
At a mobile point on such a circle some word has precisely this circle as its
local discontinuity set, even when other circles pass through the same point.
-/

@[expose] public section

open Filter Topology Set TDCSG.Family

namespace TDCSG.Exterior

/-- Unrestricted word images of the two generator centres. -/
def centers (n : ℕ) : Set ℂ :=
  {c | ∃ (w : List Letter) (l : Letter), globalWord n w l.center = c}

/-- Points where some physical exterior word is discontinuous. -/
def Locus (n : ℕ) (r : ℝ) : Set ℂ :=
  {x | ∃ w, ¬ ContinuousAt (run n r w) x}

variable {n : ℕ} {r : ℝ} {x c : ℂ}

private theorem continuousAt_snoc {w : List Letter} {l : Letter}
    (hw : ContinuousAt (run n r w) x) (hl : dist (run n r w x) l.center ≠ r) :
    ContinuousAt (run n r (w ++ [l])) x := by
  have hd : ContinuousAt (fun z ↦ dist (run n r w z) l.center) x := hw.dist continuousAt_const
  rcases hl.lt_or_gt with h | h
  · apply hw.congr_of_eventuallyEq
    filter_upwards [hd.eventually (gt_mem_nhds h)] with z hz
    rw [run_append, run, run, step, ite_eq_right (not_lt.mpr hz.le)]
  · have hg : Continuous (l.glob n) := by unfold Letter.glob; fun_prop
    apply (hg.continuousAt.comp hw).congr_of_eventuallyEq
    filter_upwards [hd.eventually (lt_mem_nhds h)] with z hz
    rw [run_append, run, run, step, ite_eq_left hz]
    rfl

private theorem contact_of_discontinuous {w : List Letter}
    (h : ¬ ContinuousAt (run n r w) x) : ∃ c ∈ centers n, dist x c = r := by
  induction w using List.reverseRecOn with
  | nil => exact (h continuousAt_id).elim
  | append_singleton w l ih =>
    by_cases hw : ContinuousAt (run n r w) x
    · have hd : dist (run n r w x) l.center = r :=
        by_contra fun hn ↦ h (continuousAt_snoc (l := l) hw hn)
      obtain ⟨m, ⟨hm, hc⟩, -⟩ := Branch.partition n r w x
      rw [Branch.run_eq hm hc, ← dist_pull] at hd
      exact ⟨_, ⟨_, l, rfl⟩, hd⟩
    · exact ih hw

private theorem continuousAt_lens (ha : dist x (-1 : ℂ) < r) (hb : dist x 1 < r)
    (n : ℕ) (w : List Letter) : ContinuousAt (run n r w) x := by
  apply continuousAt_id.congr_of_eventuallyEq
  have ho : IsOpen {z : ℂ | dist z (-1 : ℂ) < r ∧ dist z 1 < r} :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  filter_upwards [ho.mem_nhds ⟨ha, hb⟩] with z hz
  exact run_of_not_mobile (fun hm ↦ hm.elim hz.1.asymm hz.2.asymm) n w

/-- A mobile source can realize the specified test centre after an active prefix
whenever the source is on or outside the specified circle. -/
theorem exists_active_pull (hn : 2 < n) (hx : Mobile r x)
    (hc : c ∈ centers n) (hd : r ≤ dist x c) :
    ∃ w l, pull n w l = c ∧ Active n r w x := by
  obtain ⟨g, i, rfl⟩ := hc
  obtain ⟨l, m, hlm, hi⟩ : ∃ l m : Letter, (l = .a ∧ m = .b ∨ l = .b ∧ m = .a) ∧
      i.center = l.center := by
    cases i
    · exact ⟨.a, .b, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨.a, .b, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨.b, .a, .inr ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨.b, .a, .inr ⟨rfl, rfl⟩, rfl⟩
  rw [hi] at hd ⊢
  let f := g.reverse.map inverseLetter
  have hf : r ≤ dist (globalWord n f x) l.center := by
    rw [← (isometry_global n f).dist_eq] at hd
    unfold f at *
    rwa [globalWord_reverse_inverse] at hd
  obtain ⟨j, hj⟩ := exists_far_turn (by omega : 1 < n) l m hlm (globalWord n f x)
  let t := f ++ List.replicate j l
  have ht : Mobile r (globalWord n t x) := by
    unfold t
    rw [globalWord_append]
    have h := hf.trans_lt hj
    cases m <;> first | exact .inl h | exact .inr h
  obtain ⟨w, hw, he⟩ := active_word_of_mobile hn hx t ht
  refine ⟨w, l, ?_, hw⟩
  have hg : globalWord n w (globalWord n g l.center) = l.center := by
    rw [he, globalWord_append, globalWord_reverse_inverse, Branch.global_block]
    simp
  exact (congrArg (globalWord n (w.reverse.map inverseLetter)) hg.symm).trans
    (globalWord_reverse_inverse ..)

/-- On or outside a test circle, an active prefix can realize exactly the unrestricted
centres at a mobile point, and only the two initial centres at a fixed point. -/
theorem active_pull_iff (hn : 2 < n) (hd : r ≤ dist x c) :
    (∃ w l, pull n w l = c ∧ Active n r w x) ↔
      c ∈ centers n ∧ (Mobile r x ∨ c = -1 ∨ c = 1) := by
  constructor
  · rintro ⟨w, l, rfl, ha⟩
    refine ⟨⟨_, l, rfl⟩, ?_⟩
    cases w with
    | nil =>
      right
      cases l <;> first | exact .inl rfl | exact .inr rfl
    | cons i w =>
      left
      rw [Active] at ha
      cases i <;> first | exact .inl ha.1 | exact .inr ha.1
  · rintro ⟨hc, hx | rfl | rfl⟩
    · exact exists_active_pull hn hx hc hd
    · exact ⟨[], .a, rfl, trivial⟩
    · exact ⟨[], .b, rfl, trivial⟩

/-- An unrestricted circle through a mobile point is the sole local cut of
a word whose entire prefix before the last test is active. -/
theorem exists_local_cut (hn : 2 < n) (hr : 0 < r) (hx : Mobile r x)
    (hc : c ∈ centers n) (hd : dist x c = r) :
    ∃ w l, pull n w l = c ∧ Active n r w x ∧
      ∀ᶠ z in 𝓝 x, (¬ ContinuousAt (run n r (w ++ [l])) z) ↔ dist z c = r := by
  obtain ⟨w, l, he, hw⟩ := exists_active_pull hn hx hc hd.ge
  refine ⟨w, l, he, hw, ?_⟩
  filter_upwards [(isOpen_active n r w).mem_nhds hw] with z hz
  change Active n r w z at hz
  rw [← he]
  refine ⟨fun h ↦ ?_, discontinuous_snoc (by omega) hr hz⟩
  have hp : ContinuousAt (run n r w) z := by
    apply (isometry_global n w).continuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_active n r w).mem_nhds hz] with y hy
    exact Active.run_eq hy
  by_contra hne
  rw [dist_pull, ← hz.run_eq] at hne
  exact h (continuousAt_snoc hp hne)

/-- The union of all word discontinuities consists of the unrestricted test
circles with the open lens removed. -/
theorem mem_locus_iff (hn : 2 < n) (hr : 0 < r) :
    x ∈ Locus n r ↔ (r ≤ dist x (-1 : ℂ) ∨ r ≤ dist x 1) ∧
      ∃ c ∈ centers n, dist x c = r := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨?_, contact_of_discontinuous hw⟩
    by_contra! h
    exact hw (continuousAt_lens h.1 h.2 n w)
  · rintro ⟨hx, c, hc, hd⟩
    by_cases hm : Mobile r x
    · obtain ⟨w, l, he, ha, -⟩ := exists_local_cut hn hr hm hc hd
      exact ⟨_, discontinuous_snoc (l := l) (by omega) hr ha (by rwa [he])⟩
    · have h (l : Letter) (hl : dist x l.center = r) : x ∈ Locus n r :=
        ⟨_, discontinuous_snoc (l := l) (w := []) (by omega) hr trivial hl⟩
      rcases hx with ha | hb
      · exact h .a (le_antisymm (le_of_not_gt fun ht ↦ hm (.inl ht)) ha)
      · exact h .b (le_antisymm (le_of_not_gt fun ht ↦ hm (.inr ht)) hb)

/-- Set form of the discontinuity locus classification. -/
theorem locus_eq (hn : 2 < n) (hr : 0 < r) :
    Locus n r = {x | (r ≤ dist x (-1 : ℂ) ∨ r ≤ dist x 1) ∧
      ∃ c ∈ centers n, dist x c = r} :=
  Set.ext fun _ ↦ mem_locus_iff hn hr

end TDCSG.Exterior

end
