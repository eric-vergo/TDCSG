/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.ParkedSpin

open Metric TDCSG.Family TDCSG.Physics.ParkedSpin

open Classical in
/-- On the strict six-site register at radius two, the pair of parked sites
can be negated, and no word can negate just the first parked site. -/
example : ∃ (P : Register 4 2) (p q : Label P), p ≠ q ∧
    (∀ i : ZMod 4, dist (P.site i) TDCSG.rightCenter < 2 ↔ i.val < 2) ∧
    (∃ w, Realizes P w {p, q}) ∧ ¬ ∃ w, Realizes P w {p} := by
  obtain ⟨P, hm⟩ := exists_at_two (N := 4) (k := 2) (by decide) (by decide) (by decide)
  let p : Label P := .inr ⟨0, (hm 0).mpr (by decide)⟩
  let q : Label P := .inr ⟨1, (hm 1).mpr (by decide)⟩
  have hpq : p ≠ q := by
    intro h
    have h01 : (0 : ZMod 4) = 1 := congrArg Subtype.val (Sum.inr.inj h)
    exact (by decide : (0 : ZMod 4) ≠ 1) h01
  refine ⟨P, p, q, hpq, hm, ?_, ?_⟩
  · apply (classification P _).mpr
    right
    simp [hpq]
  · rintro ⟨w, hw⟩
    have he := even_of_realizes P (show Even (4 : ℕ) by decide) hw
    simp at he

open Classical in
/-- At radius two and odd left order a single parked site can be negated
using only products of conjugates of the left full turn. -/
example : ∃ (P : Register 5 2) (j : {i // dist (P.site i) TDCSG.rightCenter < 2}) (w : TDCSG.Physics.SpinMask.Word),
    TDCSG.Physics.SpinMask.eval 5 2 2 w ∈ leftTests 5 2 ∧ Realizes P w {.inr j} := by
  obtain ⟨P, hm⟩ := exists_at_two (N := 5) (k := 2) (by decide) (by decide) (by decide)
  let j : {i // dist (P.site i) TDCSG.rightCenter < 2} := ⟨0, (hm 0).mpr (by decide)⟩
  obtain ⟨w, hg, hw⟩ := realizes_by_left_tests P {.inr j} (.inl (by decide))
  exact ⟨P, j, w, hg, hw⟩

#print axioms exists_at_two
#print axioms realizes_by_left_tests
#print axioms even_of_realizes
#print axioms classification
