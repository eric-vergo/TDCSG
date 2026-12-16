/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimShift

/-!
# Cyclic words and repeatable guards for centered rim codes
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

open Deletion

variable {α : Type} {R : α → α → Prop} {a b : α} {x : List α}

private theorem chain_rotate (hx : x.IsChain R)
    (hclose : ∀ a ∈ x.getLast?, ∀ b ∈ x.head?, R a b) (t : ℕ) :
    (x.rotate t).IsChain R := by
  have hd := hx.append hx hclose
  rw [List.rotate_eq_drop_append_take_mod]
  generalize t % x.length = j
  rw [← List.take_append_drop j x] at hd
  rw [List.append_assoc, ← List.append_assoc _ (x.take j)] at hd
  exact hd.right_of_append.left_of_append

/-- A single bridging letter closes every nonempty admissible word. -/
theorem close_word (bridge : ∀ a b, ∃ c, R a c ∧ R c b) (hx : x ≠ [])
    (hc : x.IsChain R) : ∃ c, ∀ t, ((x ++ [c]).rotate t).IsChain R := by
  obtain ⟨c, hlast, hhead⟩ := bridge (x.getLast hx) (x.head hx)
  have hs : (x ++ [c]).IsChain R :=
    hc.append (by simp) (by simpa [List.getLast?_eq_some_getLast hx] using hlast)
  exact ⟨c, chain_rotate hs
    (by simpa [List.head?_append_of_ne_nil _ hx, List.head?_eq_some_head hx] using hhead)⟩

/-- Repeatable guards with a closing edge can pad a nonempty word using one bridge at each end. -/
theorem pad_word (bridge : ∀ a b, ∃ c, R a c ∧ R c b) (ha : R a a) (hb : R b b)
    (hba : R b a) (hx : x ≠ []) (hc : x.IsChain R) :
    ∃ u v, ∀ t,
      ((List.replicate 32 a ++ [u] ++ x ++ [v] ++ List.replicate 32 b).rotate t).IsChain R := by
  obtain ⟨u, hau, hux⟩ := bridge a (x.head hx)
  obtain ⟨v, hxv, hvb⟩ := bridge (x.getLast hx) b
  have hs : (List.replicate 32 a ++ [u]).IsChain R :=
    (List.isChain_replicate_of_rel 32 ha).append (by simp)
      (by simpa [List.getLast?_replicate] using hau)
  have hsx : ((List.replicate 32 a ++ [u]) ++ x).IsChain R :=
    hs.append hc (by simpa [List.head?_eq_some_head hx] using hux)
  have hprefix : (List.replicate 32 a ++ [u] ++ x ++ [v]).IsChain R := by
    apply hsx.append (by simp)
    rw [List.getLast?_append_of_ne_nil _ hx]
    simpa [List.getLast?_eq_some_getLast hx] using hxv
  have hp : (List.replicate 32 a ++ [u] ++ x ++ [v] ++ List.replicate 32 b).IsChain R := by
    apply hprefix.append (List.isChain_replicate_of_rel 32 hb)
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    simpa [List.head?_replicate] using hvb
  refine ⟨u, v, chain_rotate hp ?_⟩
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simpa [List.head?_replicate, List.getLast?_replicate] using hba

/-- Each side has two distinct repeatable intermediate-scale letters and a closing edge. -/
theorem loops_intermediate : ∃ a b c d : Deletion.Letter Bool, a ≠ b ∧ c ≠ d ∧
    a.1 = false ∧ b.1 = false ∧ c.1 = true ∧ d.1 = true ∧
    Next largeStay a a ∧ Next largeStay b b ∧ Next largeStay b a ∧
    Next largeStay c c ∧ Next largeStay d d ∧ Next largeStay d c := by
  exact ⟨(false, true, true), (false, false, false), (true, true, true), (true, false, false),
    by decide⟩

/-- Each side has two distinct repeatable fine-scale letters and a closing edge. -/
theorem loops_fine : ∃ a b c d : Deletion.Letter (Option Bool), a ≠ b ∧ c ≠ d ∧
    a.1 = false ∧ b.1 = false ∧ c.1 = true ∧ d.1 = true ∧
    Next id a a ∧ Next id b b ∧ Next id b a ∧ Next id c c ∧ Next id d d ∧ Next id d c := by
  exact ⟨(false, some false, some false), (false, some true, some true),
    (true, some false, some false), (true, some true, some true), by decide⟩

end TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered
