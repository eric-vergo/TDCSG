/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import Lean.Data.Name

/-!
# Data of the film of the chapter on checking the proof

*From a sentence to its proof* grows a tree from the main theorem down to the facts of the earlier
chapters. `nodes` lists its statements with the declaration behind each, `edges` which statement
uses which, `axioms` the axioms at the bottom, and `toTrust` the definitions a reader has to read.

This library does not import the proof. The library `TDCSGExamples` does, and checks there
(`TDCSGExamples.ProofTree`) that every declaration of `nodes` exists, that `edges` are the uses
found in the proof terms, that the main theorem uses the axioms of `axioms` and no others, and that
`toTrust` are the definitions of the statement.
-/

namespace TDCSGFigures.Films.Proof

open Lean (Name)

/-- A statement of the tree. -/
structure Node where
  /-- The Lean declaration. -/
  decl : Name
  /-- What it says, in plain words. -/
  text : String
  /-- The chapter with its picture; `0` for the main theorem. -/
  chapter : Nat

/-- The statements, the main theorem first. The words are an *illustration*; the declaration is what
is proved. -/
def nodes : List Node :=
  [⟨`FiveDisk.finite_iff, "The group is finite exactly when r < √(3 + φ).", 0⟩,
    ⟨`TDCSG.CriticalRadius.finite_GG_five_iff, "The same, for the group of the chapters.", 0⟩,
    ⟨`TDCSG.Five.finite_GG_of_lt, "Below this radius the group is finite.", 5⟩,
    ⟨`TDCSG.Five.infinite_orbit_zero, "From this radius on the point 0 has infinitely many places.",
      2⟩,
    ⟨`TDCSG.Five.applyWord_word₁, "The first word slides the first piece of the chord.", 2⟩,
    ⟨`TDCSG.Five.applyWord_word₂, "The second word slides the second piece.", 2⟩,
    ⟨`TDCSG.Five.applyWord_word₃, "The third word slides the third piece.", 2⟩,
    ⟨`TDCSG.Five.exists_abs_le_of_centerReach, "The counters stay in a box.", 5⟩,
    ⟨`TDCSG.Five.exists_centerReach_of_mem_orbit, "A place is a center and a turn.", 3⟩,
    ⟨`TDCSG.Five.framed_of_mem_orbit, "The centers in use stay in the window.", 3⟩,
    ⟨`SimpleGraph.Reachable.mem_or_exists_adj_of_leaf,
      "A walk gets past a dead end by one step at most.", 5⟩,
    ⟨`TDCSG.Five.exists_isGoodLevel, "Every counter has walls on both sides.", 4⟩,
    ⟨`TDCSG.Five.IsGoodLevel.leaf, "A stair at a wall ends in a dead end.", 4⟩,
    ⟨`TDCSG.Five.exists_abs_le_forall_lt_abs_add_mul,
      "A turning point keeps coming to a short arc.", 4⟩,
    ⟨`TDCSG.Five.re_proj_mul_conj_dir, "The stairs of a floor stand on evenly spaced lines.", 4⟩,
    ⟨`TDCSG.Five.div_two_lt_norm_sub_of_le_re, "Beyond the line a slanted step leaves the window.",
      4⟩]

/-- Which statement uses which, by their numbers in `nodes`: `(i, j)` if the proof of the statement
`i` rests on the statement `j`, and not only by way of another statement of the list. -/
def edges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (1, 3), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (7, 10), (7, 11), (7, 12),
    (8, 9), (11, 13), (12, 14), (12, 15)]

/-- The axioms of the main theorem. -/
def axioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- What a reader has to read to trust the main theorem: the statement and the definitions of this
repository that it uses. All other notions in them are Mathlib's. -/
def toTrust : List Name := [`FiveDisk.finite_iff, `FiveDisk.group, `FiveDisk.radius]

/-- *Illustration.* The pieces of the claim in words and in Lean, in the order of the words, for the
step in which the one turns into the other. -/
def matching : List (String × String) :=
  [("For every radius r", "(r : ℝ)"), ("the group of the two disks", "group r"),
    ("is finite", "Finite"), ("exactly when", "↔"), ("r is smaller than", "r <"),
    ("√(3 + φ)", "radius")]

end TDCSGFigures.Films.Proof
