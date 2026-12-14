/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Ordered survivor matchings in a common erased cell

An order embedding on each route forces every closed orbit of the cross-route
matching to consist of a single fixed row.
-/

@[expose] public section

namespace TDCSG.Physics.LossCirculation

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- Cross-route matches preserve the ordering of their source rows whenever
both routes preserve order on the relevant cell. -/
theorem match_lt_of_lt (plus minus : X → Y) (hplus : StrictMono plus)
    (hminus : StrictMono minus) {x x' y y' : X}
    (h : plus x = minus y) (h' : plus x' = minus y') (hx : x < x') : y < y' := by
  apply hminus.lt_iff_lt.mp
  rw [← h, ← h']
  exact hplus hx

/-- An ordered self-matching has no nontrivial periodic orbit. This can be
applied to the subtype of vertices on a proposed matching cycle. -/
theorem periodic_match_eq (f : X → X) (hf : StrictMono f) {x : X} {n : ℕ}
    (hn : 0 < n) (closed : f^[n] x = x) : f x = x := by
  by_contra hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rcases lt_or_gt_of_ne hne with hdown | hup
  · have hh (j : ℕ) : f^[j + 1] x < x := by
      induction j with
      | zero => simpa using hdown
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (hf ih).trans hdown
    exact (hh k).ne closed
  · have hh (j : ℕ) : x < f^[j + 1] x := by
      induction j with
      | zero => simpa using hup
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hup.trans (hf ih)
    exact (hh k).ne closed.symm

end TDCSG.Physics.LossCirculation
