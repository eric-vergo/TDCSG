/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.FourierOrbit

/-!
# Signed words on the adjacent squares

Words are in chronological order. A letter specifies a center and an orientation.
The phase counter records eighth roots of unity at the input site.
-/

@[expose] public section

namespace TDCSG.Smoothing.SquareLift

open FourierOrbit

abbrev Site := Fin 6
abbrev Letter := Bool × Bool
abbrev Word := List Letter

/-- The left positive quarter turn. -/
def A : Letter := (false, true)

/-- The right positive quarter turn. -/
def B : Letter := (true, true)

/-- Same center, opposite orientation. -/
def back (l : Letter) : Letter := (l.1, !l.2)

/-- Site permutations in the order of the square chart. -/
def move : Letter → Site → Site
  | (false, true) => ![1, 2, 3, 0, 4, 5]
  | (false, false) => ![3, 0, 1, 2, 4, 5]
  | (true, true) => ![4, 0, 2, 3, 5, 1]
  | (true, false) => ![1, 5, 2, 3, 0, 4]

/-- Half-angle in units of one eighth of a revolution. -/
def tick (l : Letter) (i : Site) : Fin 8 :=
  if move l i = i then 0 else if l.2 then 1 else 7

theorem move_eq_next (l : Letter) (i : Site) :
    move l i = squaresAtEdge.next l.1 l.2 i := by
  revert l i
  decide +kernel

theorem move_eq_self_iff (l : Letter) (i : Site) :
    move l i = i ↔ squaresAtEdge.radiusSq l.1 (squaresAtEdge.site i) ≠ squaresAtEdge.active := by
  revert l i
  decide +kernel

/-- Destination of a site. -/
def dest : Word → Site → Site
  | [], i => i
  | l :: w, i => dest w (move l i)

/-- Total signed half-angle modulo a full turn. -/
def ticks : Word → Site → Fin 8
  | [], _ => 0
  | l :: w, i => tick l i + ticks w (move l i)

theorem dest_append (u v : Word) (i : Site) :
    dest (u ++ v) i = dest v (dest u i) := by
  induction u generalizing i <;> simp [dest, *]

theorem ticks_append (u v : Word) (i : Site) :
    ticks (u ++ v) i = ticks u i + ticks v (dest u i) := by
  induction u generalizing i <;> simp [ticks, dest, *, add_assoc]

/-- The inverse path in chronological order. -/
def undo (w : Word) : Word := w.reverse.map back

theorem dest_undo (w : Word) (i : Site) : dest (undo w) (dest w i) = i := by
  have hm : ∀ l i, move (back l) (move l i) = i := by decide +kernel
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    rw [show undo (l :: w) = undo w ++ [back l] by simp [undo], dest, dest_append, ih]
    exact hm _ _

theorem ticks_undo (w : Word) (i : Site) : ticks w i + ticks (undo w) (dest w i) = 0 := by
  have ht : ∀ l i, tick l i + tick (back l) (move l i) = 0 := by decide +kernel
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    rw [show undo (l :: w) = undo w ++ [back l] by simp [undo], dest, ticks, ticks_append,
      dest_undo, ticks, ticks, add_zero, ← add_assoc, add_assoc (tick l i), ih, add_zero, ht]

/-- The permutation obtained by forgetting the phases. -/
def perm (w : Word) : Equiv.Perm Site where
  toFun := dest w
  invFun := dest (undo w)
  left_inv := dest_undo w
  right_inv i := by
    have h : undo (undo w) = w := by
      simp [undo, show back ∘ back = id from by funext l; revert l; decide +kernel]
    simpa only [h] using dest_undo (undo w) i

/-- Choose fixed orientations for the two centers. -/
def letter (left right side : Bool) : Letter := (side, if side then right else left)

/-- Seven forward steps give the inverse on both sites and phases. -/
def forward (left right : Bool) (l : Letter) : List Bool :=
  if l = letter left right l.1 then [l.1] else List.replicate 7 l.1

theorem forward_spec (left right : Bool) (l : Letter) (i : Site) :
    let u := (forward left right l).map (letter left right)
    dest u i = move l i ∧ ticks u i = tick l i := by
  revert left right l i
  decide +kernel

theorem forward_word (left right : Bool) (w : Word) :
    ∃ v : List Bool, ∀ i, dest (v.map (letter left right)) i = dest w i ∧
      ticks (v.map (letter left right)) i = ticks w i := by
  induction w with
  | nil => exact ⟨[], fun _ ↦ ⟨rfl, rfl⟩⟩
  | cons l w ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨forward left right l ++ v, fun i ↦ ?_⟩
    obtain ⟨hd, ht⟩ := forward_spec left right l i
    rw [List.map_append, dest_append, ticks_append, hd, ht, (hv _).1, (hv _).2]
    exact ⟨rfl, rfl⟩

-- In one-based labels, T cycles (1 5 6 3 4), fixing 2, and H cycles (4 3 5 6), fixing 2, 1.
private def T : Word := [B, A]
private def H : Word := [back A, back A, B, A, A]

private def second (i : Site) : Word :=
  (List.replicate (![0, 0, 2, 1, 4, 3] i) T).flatten

private def first (i : Site) : Word := if i = 1 then [] else second i ++ [A]

private def third (i : Site) : Word :=
  (List.replicate (![0, 0, 0, 1, 3, 2] i) H).flatten

private theorem normalize_pair (i j : Site) (hij : i ≠ j) :
    ∃ w, dest w i = 1 ∧ dest w j = 0 := by
  have hf : ∀ i, dest (first i) i = 1 := by decide +kernel
  have hs : ∀ i, i ≠ 1 → dest (second i) 1 = 1 ∧ dest (second i) i = 0 := by decide +kernel
  have h : dest (first i) j ≠ 1 :=
    fun e ↦ hij ((perm (first i)).injective ((hf i).trans e.symm))
  refine ⟨first i ++ second (dest (first i) j), ?_⟩
  rw [dest_append, dest_append, hf]
  exact hs _ h

private theorem normalize_triple (f : Fin 3 → Site) (hf : Function.Injective f) :
    ∃ w, ∀ i, dest w (f i) = (![1, 0, 2] : Fin 3 → Site) i := by
  obtain ⟨w, hw, hw'⟩ := normalize_pair (f 0) (f 1) (hf.ne (by decide))
  have ht : ∀ i, i ≠ 1 → i ≠ 0 →
      dest (third i) 1 = 1 ∧ dest (third i) 0 = 0 ∧ dest (third i) i = 2 := by decide +kernel
  have ne (i : Fin 3) (hi : 2 ≠ i) : dest w (f 2) ≠ dest w (f i) :=
    (perm w).injective.ne (hf.ne hi)
  obtain ⟨h₁, h₂, h₃⟩ := ht (dest w (f 2))
    (by rw [← hw]; exact ne 0 (by decide)) (by rw [← hw']; exact ne 1 (by decide))
  refine ⟨w ++ third (dest w (f 2)), fun i ↦ ?_⟩
  rw [dest_append]
  fin_cases i
  · exact (congrArg (dest _) hw).trans h₁
  · exact (congrArg (dest _) hw').trans h₂
  · exact h₃

/-- One signed word simultaneously takes any three distinct sites to any other ordered triple. -/
theorem three_transitive (f g : Fin 3 → Site) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ w, ∀ i, perm w (f i) = g i := by
  obtain ⟨u, hu⟩ := normalize_triple f hf
  obtain ⟨v, hv⟩ := normalize_triple g hg
  refine ⟨u ++ undo v, fun i ↦ ?_⟩
  change dest _ _ = _
  rw [dest_append, hu, ← hv, dest_undo]

/-- Ten signed steps giving opposite quarter phases on sites one and five. -/
def loopWord : Word := [A, A, B, A, back B, back A, back B, back B, back A, B]

theorem loopWord_spec (i : Site) : dest loopWord i = i ∧
    ticks loopWord i = if i = 0 then 2 else if i = 4 then 6 else 0 := by
  revert i
  decide +kernel

/-- Carry the chosen pair to the two marked sites, run the loop, and retrace. -/
theorem pair_loop (x y : Site) (h : x ≠ y) :
    ∃ w, ∀ i, dest w i = i ∧ ticks w i = if i = x then 2 else if i = y then 6 else 0 := by
  obtain ⟨u, hx, hy⟩ := normalize_pair x y h
  let v := u ++ [B]
  have hvx : dest v x = 0 := by unfold v; rw [dest_append, hx]; rfl
  have hvy : dest v y = 4 := by unfold v; rw [dest_append, hy]; rfl
  have he (i j : Site) : dest v i = dest v j ↔ i = j := (perm v).injective.eq_iff
  refine ⟨v ++ loopWord ++ undo v, fun i ↦ ?_⟩
  rw [ticks_append, ticks_append, dest_append, dest_append, (loopWord_spec _).1, dest_undo,
    (loopWord_spec _).2, add_right_comm, ticks_undo, zero_add, ← hvx, ← hvy]
  simp only [he, and_self]

end TDCSG.Smoothing.SquareLift
