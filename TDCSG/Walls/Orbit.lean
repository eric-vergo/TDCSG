/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Detour
import TDCSG.Walls.BranchExceptions
import TDCSG.Walls.Escape
import TDCSG.Walls.Transverse

/-!
# Exterior orbit classification

For order at least three, if both endpoints of an affine word are mobile,
an active word at the initial point has the same unrestricted action everywhere.
Consequently every mobile orbit is exactly the unrestricted orbit restricted to
the mobile set. Every other orbit is a singleton.
-/

@[expose] public section

open Set TDCSG.Family

namespace TDCSG.Exterior

/-- The point lies strictly outside at least one of the two closed disks. -/
def Mobile (r : ℝ) (x : ℂ) : Prop := r < dist x (-1 : ℂ) ∨ r < dist x (1 : ℂ)

/-- Endpoints reachable by the physical exterior action. -/
def orbit (n : ℕ) (r : ℝ) (x : ℂ) : Set ℂ := {y | ∃ w, run n r w x = y}

variable {n : ℕ} {r : ℝ} {x y : ℂ}

theorem isOpen_mobile (r : ℝ) : IsOpen {x | Mobile r x} :=
  (isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := (-1 : ℂ))))).union
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))

/-- A point in both closed disks is fixed, including contacts on either boundary. -/
theorem run_of_not_mobile (hx : ¬ Mobile r x) (n : ℕ) (w : List Letter) :
    run n r w x = x := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have h : ¬ r < dist x l.center := by
      intro hl
      apply hx
      cases l <;> first | exact .inl hl | exact .inr hl
    rw [run, step, ite_eq_right h, ih]

theorem orbit_of_not_mobile (hx : ¬ Mobile r x) (n : ℕ) : orbit n r x = {x} := by
  ext y
  simp [orbit, run_of_not_mobile hx, eq_comm]

theorem Mobile.run (hx : Mobile r x) (n : ℕ) (w : List Letter) : Mobile r (run n r w x) := by
  by_contra h
  have he := run_of_not_mobile h n (w.reverse.map inverseLetter)
  rw [run_inverse] at he
  exact h (he ▸ hx)

/-- Prescribe an entire affine motion by testing only the two endpoints. -/
theorem active_word_of_mobile (hn : 2 < n) (hx : Mobile r x) (g : List Letter)
    (hy : Mobile r (globalWord n g x)) :
    ∃ v, Active n r v x ∧ globalWord n v = globalWord n g := by
  let s := globalWord n g 1 - globalWord n g 0
  have hs : s ≠ 0 := sub_ne_zero.mpr ((isometry_global n g).injective.ne one_ne_zero)
  have hlin (z t : ℂ) : globalWord n g (z + t) = globalWord n g z + s * t := by
    have h (a : ℂ) : globalWord n g a = globalWord n g 0 + a * s := by
      simpa only [sub_zero, mul_one, zero_add] using Branch.affine n g 0 1 a
    rw [h (z + t), h z]
    ring
  obtain ⟨d, hd, w, hw, ha⟩ := exists_escape (show 1 < n by omega) hx
  obtain ⟨e, he, t, ht, hb⟩ := exists_escape (show 1 < n by omega) hy
  obtain ⟨c, hdc, hec, u, hu⟩ := transverse_shift hn hd he hs hw
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hdc
  let u' := g.reverse.map inverseLetter ++ u ++ g
  have hu' (z : ℂ) : globalWord n u' z = z + s * c := by
    have hi : globalWord n g (globalWord n (g.reverse.map inverseLetter) z) = z := by
      apply (isometry_global n (g.reverse.map inverseLetter)).injective
      rw [globalWord_reverse_inverse]
    unfold u'
    rw [globalWord_append, globalWord_append, hu, hlin, hi]
  obtain ⟨R, hR⟩ := active_at_infinity n r g
  obtain ⟨K, hk, ⟨a, hva, hga⟩, b, hvb, hgb⟩ :=
    ((far_along (x := x) hc R).and ((detour hw ha hu hdc).and (detour ht hb hu' hec))).exists
  have hmid : Active n r g (run n r a x) := by
    rw [hva.run_eq, hga]
    exact hR _ hk
  have hcomm (z : ℂ) : globalWord n g (globalWord n a z) =
      globalWord n b (globalWord n g z) := by
    rw [hga, hlin, hgb, mul_left_comm s]
  refine ⟨a ++ g ++ b.reverse.map inverseLetter, ?_, ?_⟩
  · refine (active_append ..).mpr ⟨(active_append ..).mpr ⟨hva, hmid⟩, ?_⟩
    rw [run_append, hmid.run_eq, hva.run_eq, hcomm]
    exact hvb.reverse_inverse
  · funext z
    rw [globalWord_append, globalWord_append, hcomm, globalWord_reverse_inverse]

/-- A mobile orbit contains precisely the mobile unrestricted endpoints. -/
theorem mem_orbit_iff (hn : 2 < n) (hx : Mobile r x) :
    y ∈ orbit n r x ↔ Mobile r y ∧ ∃ g, globalWord n g x = y := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨m, ⟨hm, hc⟩, -⟩ := Branch.partition n r w x
    exact ⟨hx.run n w, _, (Branch.run_eq hm hc).symm⟩
  · rintro ⟨hy, g, rfl⟩
    obtain ⟨v, hv, he⟩ := active_word_of_mobile hn hx g hy
    exact ⟨v, by rw [hv.run_eq, he]⟩

end TDCSG.Exterior

end
