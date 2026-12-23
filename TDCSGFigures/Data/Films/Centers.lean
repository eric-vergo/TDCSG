/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on centers

* *Hold the point, move the disks*: the frames of the word are `TDCSGFigures.Examples.short_frames`.
  `shortWalk` is the walk through the six centers, `shortMoves` the counter that each of its steps
  changes, and `swungPlaces` the five places of the right center while the left disk turns.
* *Near is not enough*: `nearPaths` gives for each label of `TDCSGFigures.Examples.nearLabels` a
  walk of unit steps from `0` to it, alternately forward and backward.
-/

namespace TDCSGFigures.Films.Centers

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-! ### The walk through six centers -/

/-- The walk of the word through the six centers, in the order in which the frames meet them:
`0, e₀, e₀ - e₁, e₀, e₀ - e₂, e₀, e₀ - e₃, e₀, e₀ - e₄, e₀, 0`. -/
def shortWalk : List Label := walkFrom zeroLabel [0, 1, 1, 2, 2, 3, 3, 4, 4, 0]

/-- The counter each step changes, and by how much. -/
def shortMoves : List (Option (Nat × Int)) := counterMoves shortWalk

/-- The left centers of the walk are those of the frames of the word, without the repetitions of the
long wait; every step is an edge of the center graph, and the walk meets all six labels. -/
theorem shortWalk_frames :
    (shortWalk.filter (weight · == 0)) =
        [#[0, 0, 0, 0, 0], #[1, -1, 0, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, 0, -1, 0],
          #[1, 0, 0, 0, -1], #[0, 0, 0, 0, 0]] ∧
      ((frames radiusSq shortX shortWord).map (·.1)).eraseReps =
        shortWalk.filter (weight · == 0) ∧
      (shortWalk.zip shortWalk.tail).all
        (fun (n, m) => (neighbours radiusSq shortX n).contains m) = true ∧
      shortLabels.all (shortWalk.contains ·) = true := by
  rw [neighbours, inWindow_radiusSq]
  decide +kernel

/-- Each step changes one counter by one, up from a left center and down from a right one; so the
counters add up to `0` at the left centers and to `1` at the right ones. -/
theorem shortMoves_eq :
    shortMoves = [some (0, 1), some (1, -1), some (1, 1), some (2, -1), some (2, 1), some (3, -1),
        some (3, 1), some (4, -1), some (4, 1), some (0, -1)] ∧
      shortWalk.map weight = [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] := by
  decide +kernel

/-- The five places `e₀ - e₂ + eⱼ`, `j = 3, 4, 0, 1, 2`, through which the right center swings while
the left disk turns five times. -/
def swungPlaces : List Label := [3, 4, 0, 1, 2].map (shift #[1, 0, -1, 0, 0] · 1)

/-- The first four are outside the window, the last one is `e₀`. -/
theorem swungPlaces_outside :
    swungPlaces.map (inWindow radiusSq shortX) = [false, false, false, false, true] ∧
      swungPlaces.getLast? = some #[1, 0, 0, 0, 0] := by
  decide +kernel

/-! ### Large counts near the start -/

/-- The directions of the steps of a walk from `0` to each of the labels `nearLabels`, chosen so
that the walk stays near the start. -/
def nearPaths : List (List Nat) :=
  [[1, 2, 4, 3], [0, 1, 0, 4], [1, 0, 4, 3, 4, 0, 1, 2], [0, 1, 2, 4, 0, 1, 3, 4, 0, 1, 0, 4],
    [1, 0, 4, 3, 4, 0, 1, 0, 4, 3, 4, 0, 1, 2, 1, 0, 4, 0, 1, 2],
    [0, 1, 2, 4, 0, 1, 2, 1, 0, 4, 0, 1, 2, 4, 0, 1, 3, 4, 0, 1, 0, 4, 3, 4, 0, 1, 0, 4, 3, 1, 0,
      4]]

/-- The walks end at the labels `nearLabels`. They have as many steps as the counts require, 4, 4,
8, 12, 20 and 32, and stay within `√5` of the start, all but the first within `2`. -/
theorem nearPaths_spec :
    nearPaths.map (fun js => (walkFrom zeroLabel js).getLast?) = nearLabels.map some ∧
      nearPaths.map List.length = [4, 4, 8, 12, 20, 32] ∧
      nearLabels.map (fun n => n.foldl (fun s c => s + c.natAbs) 0) = [4, 4, 8, 12, 20, 32] ∧
      nearPaths.all (fun js => (walkFrom zeroLabel js).all fun n =>
        QSqrt.le (proj n).normSq (rat 5)) = true ∧
      nearPaths.tail.all (fun js => (walkFrom zeroLabel js).all fun n =>
        QSqrt.lt (proj n).normSq (rat 4)) = true := by
  decide +kernel

/-- The distances of the six labels from the start: `√5 ≈ 2.236`, and then each `0.618` times the
one before it, down to a number between `0.201` and `0.202`. -/
theorem near_distances :
    nearLabels.map (fun n => absQ (proj n).realPart) = [⟨0, 1⟩, ⟨5 / 2, -1 / 2⟩, ⟨-5 / 2, 3 / 2⟩,
        ⟨5, -2⟩, ⟨-15 / 2, 7 / 2⟩, ⟨25 / 2, -11 / 2⟩] ∧
      isBetween (2236 / 1000) (2237 / 1000) (⟨0, 1⟩ : QSqrt5) = true ∧
      isBetween (201 / 1000) (202 / 1000) (⟨25 / 2, -11 / 2⟩ : QSqrt5) = true := by
  decide +kernel

end TDCSGFigures.Films.Centers
