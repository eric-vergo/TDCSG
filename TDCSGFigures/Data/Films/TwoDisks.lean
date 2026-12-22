/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on two disks

* The central film plays the word `shortWordIdle` of `TDCSGFigures.Data.RunningExamples` on the
  point `z = 0.86`; `idleWalk` lists its points and the letters that act.
* The film *Order matters* plays `a b` and `b a` on the point `0` at the radius `r = 2.13`.
* The still *Finite and infinite groups* shows the 25 places of `z = 0.86` (`shortPlaces`) beside
  the first returns of `0` to the chord at the critical radius (`TDCSGFigures.chordReturns`).
-/

namespace TDCSGFigures.Films.TwoDisks

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-- The steps of the central film: the letter, the point before it, the point after it, and whether
the letter acts. -/
def idleWalk : List (Letter × ZetaFrac × ZetaFrac × Bool) :=
  let fs := frames radiusSq shortX shortWordIdle
  (shortWordIdle.zip (fs.zip fs.tail)).map fun (l, f, g) =>
    (l, pointOf shortX f, pointOf shortX g, inWindow radiusSq shortX (pivot l f))

/-- Ten of the eleven letters move the point, the fourth one does not, and the trail closes. Where
the third letter `a` has carried the point, it lies outside the right disk. -/
theorem idleWalk_moves :
    idleWalk.map (fun (_, y, z, _) => !y.same z) =
        [true, true, true, false, true, true, true, true, true, true, true] ∧
      idleWalk.map (fun (_, y, z, _) => !y.same z) = idleWalk.map (·.2.2.2) ∧
      ((idleWalk.head?.map (·.2.1)).any fun y =>
        (idleWalk.getLast?.map (·.2.2.1)).any y.same) = true := by
  decide +kernel

/-- The points of `0` under `a`, then `b`, at `r = 2.13`. -/
def pathAB : List Zeta5 := trace radiusSq [.a, .b] origin

/-- The points of `0` under `b`, then `a`, at `r = 2.13`. -/
def pathBA : List Zeta5 := trace radiusSq [.b, .a] origin

/-- **Order matters**: `a b` carries `0` to `1 + (ζ⁴ - 2) ζ⁴`, `b a` carries it to the opposite
point, and in both words both letters act. -/
theorem order_matters :
    pathAB == [origin, leftCentre + zeta 4, rightCentre + (zeta 4 - Zeta5.ofInt 2) * zeta 4] ∧
      pathBA == pathAB.map (- ·) ∧ (pathAB.getLast? == pathBA.getLast?) = false ∧
      (([Letter.a, .b].zip pathAB) ++ ([Letter.b, .a].zip pathBA)).all
        (fun (l, z) => l.covers radiusSq z) = true := by
  decide +kernel

/-- The 25 places of `z = 0.86` at `r = 2.13`, over the denominator `100`. -/
def shortPlaces : List ZetaFrac := (orbitNumerators shortX shortLabels).map fun y => ⟨y, 100⟩

/-- There are 25 of them. -/
theorem shortPlaces_length : shortPlaces.length = 25 := by
  rw [shortPlaces, List.length_map, short_orbit]

end TDCSGFigures.Films.TwoDisks
