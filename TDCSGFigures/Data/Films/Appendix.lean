/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the film of the appendix

*Two disks that do not meet* turn independently: a point of the left disk and a point of the right
disk, each with five places, have 25 joint places. The word `productWord` visits them all, one new
one with each letter. The points and radii are those of the figure (`TDCSGFigures.Early.leftSample`,
`rightSample`, `disjointLeft`, `disjointRight`).
-/

namespace TDCSGFigures.Films.Appendix

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Films

/-- The word of 24 turns: `aaaa b aaaa b aaaa b aaaa b aaaa`. -/
def productWord : List Letter :=
  let four : List Letter := [.a, .a, .a, .a]
  four ++ (List.replicate 4 (.b :: four)).flatten

/-- The turn of a letter on one point, the disks having different radii. -/
def turnPoint (l : Letter) (z : Zeta5) : Zeta5 :=
  let r : Rat := match l with
    | .a | .aInv => disjointLeft
    | .b | .bInv => disjointRight
  l.act (rat (r * r)) z

/-- The pairs of points after `0, 1, …, 24` letters. -/
def productPath : List (Zeta5 × Zeta5) :=
  productWord.scanl (fun (x, y) l => (turnPoint l x, turnPoint l y)) (leftSample, rightSample)

/-- The cell of the table after `0, 1, …, 24` letters: how many fifths of a turn the left disk has
made and how many the right one, both counted from `0` to `4`. -/
def productCells : List (Nat × Nat) :=
  productWord.scanl (fun (i, j) l => match l with
    | .a => ((i + 1) % 5, j)
    | .aInv => ((i + 4) % 5, j)
    | .b => (i, (j + 1) % 5)
    | .bInv => (i, (j + 4) % 5)) (0, 0)

/-- **The word fills the table**: it has 24 letters, the 25 cells are all different, and in each of
them the pair of points stands where that many turns bring it. The 25 pairs of points are
different. -/
theorem product_spec :
    productWord.length = 24 ∧ productCells.length = 25 ∧ allDistinct productCells = true ∧
      (productCells.zip productPath).all (fun ((i, j), x, y) =>
        x == leftCentre + (leftSample - leftCentre) * zeta (4 * i % 5) &&
          y == rightCentre + (rightSample - rightCentre) * zeta (4 * j % 5)) = true ∧
      allDistinct productPath = true := by
  decide +kernel

end TDCSGFigures.Films.Appendix
