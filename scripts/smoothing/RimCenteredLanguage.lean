/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Language checks for centered rim codes
-/

namespace RimCenteredLanguageChecks

open TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.Deletion
open TDCSG.Smoothing.Horseshoe.Rim.RimShift
open TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

private def intermediatePayload : List (Deletion.Letter Bool) :=
  [(false, true, true), (true, false, true)]

private def finePayload : List (Deletion.Letter (Option Bool)) :=
  [(false, some false, some false), (true, none, some false)]

/-- The two test payloads are legal in their given order and have no closing edge. -/
theorem payloads_need_bridges :
    intermediatePayload.IsChain (Next largeStay) ∧
    ¬(intermediatePayload.rotate 1).IsChain (Next largeStay) ∧
    finePayload.IsChain (Next id) ∧ ¬(finePayload.rotate 1).IsChain (Next id) := by
  decide

/-- Closing and padding the intermediate payload works on either side. -/
theorem intermediate_close_pad (s : Bool) :
    ∃ a b : Deletion.Letter Bool, ∃ c u v, a ≠ b ∧ a.1 = s ∧ b.1 = s ∧
      let w := List.replicate 32 a ++ [u] ++ (intermediatePayload ++ [c]) ++
        [v] ++ List.replicate 32 b
      w.length = 69 ∧ ∀ t, (w.rotate t).IsChain (Next largeStay) := by
  obtain ⟨c, hc⟩ := close_word guards_intermediate.1 (x := intermediatePayload)
    (by decide) payloads_need_bridges.1
  obtain ⟨a, b, d, e, hab, hde, ha, hb, hd, he, haa, hbb, hba, hdd, hee, hed⟩ :=
    loops_intermediate
  have hw := by simpa using hc 0
  have hne : intermediatePayload ++ [c] ≠ [] := by simp
  cases s
  · obtain ⟨u, v, hu⟩ := pad_word guards_intermediate.1 haa hbb hba hne hw
    exact ⟨a, b, c, u, v, hab, ha, hb, rfl, hu⟩
  · obtain ⟨u, v, hu⟩ := pad_word guards_intermediate.1 hdd hee hed hne hw
    exact ⟨d, e, c, u, v, hde, hd, he, rfl, hu⟩

/-- Closing and padding the fine payload works on either side. -/
theorem fine_close_pad (s : Bool) :
    ∃ a b : Deletion.Letter (Option Bool), ∃ c u v, a ≠ b ∧ a.1 = s ∧ b.1 = s ∧
      let w := List.replicate 32 a ++ [u] ++ (finePayload ++ [c]) ++ [v] ++ List.replicate 32 b
      w.length = 69 ∧ ∀ t, (w.rotate t).IsChain (Next id) := by
  obtain ⟨c, hc⟩ := close_word guards_fine.1 (x := finePayload) (by decide)
    payloads_need_bridges.2.2.1
  obtain ⟨a, b, d, e, hab, hde, ha, hb, hd, he, haa, hbb, hba, hdd, hee, hed⟩ := loops_fine
  have hw := by simpa using hc 0
  have hne : finePayload ++ [c] ≠ [] := by simp
  cases s
  · obtain ⟨u, v, hu⟩ := pad_word guards_fine.1 haa hbb hba hne hw
    exact ⟨a, b, c, u, v, hab, ha, hb, rfl, hu⟩
  · obtain ⟨u, v, hu⟩ := pad_word guards_fine.1 hdd hee hed hne hw
    exact ⟨d, e, c, u, v, hde, hd, he, rfl, hu⟩

private def a : Deletion.Letter Bool := (false, true, true)
private def b : Deletion.Letter Bool := (true, true, true)

/-- One-letter bridges and repeatable guards do not suffice without the closing edge. -/
theorem padding_needs_closing_edge :
    (∀ x y, ∃ z, Next largeStay x z ∧ Next largeStay z y) ∧
    Next largeStay a a ∧ Next largeStay b b ∧
    ¬ ∃ u v, ∀ t, ((List.replicate 32 a ++ [u] ++ [a] ++ [v] ++
      List.replicate 32 b).rotate t).IsChain (Next largeStay) := by
  refine ⟨guards_intermediate.1, by decide, by decide, ?_⟩
  rintro ⟨u, v, h⟩
  have hc : (b :: a :: (List.replicate 31 a ++ [u, a, v] ++
      List.replicate 31 b)).IsChain (Next largeStay) := h 66
  exact (by decide : ¬ Next largeStay b a) (List.isChain_cons_cons.mp hc).1

set_option linter.hashCommand false

#print axioms close_word
#print axioms pad_word
#print axioms loops_intermediate
#print axioms loops_fine
#print axioms payloads_need_bridges
#print axioms intermediate_close_pad
#print axioms fine_close_pad
#print axioms padding_needs_closing_edge

end RimCenteredLanguageChecks
