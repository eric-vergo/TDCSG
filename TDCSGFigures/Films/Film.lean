/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Style

/-!
# A film in the list of films

`Film` is a scene with the name of its files and its caption. Each part of the blueprint has a module
`TDCSGFigures.Films.<Part>` with the list of its films, and `TDCSGFigures.Films` joins the lists.
-/

namespace TDCSGFigures.Films

open PILean PILean.Picture

/-- A film with the caption that stands under it, beside those of its steps. The films of the order
five are over `Num`; a film over another field names it (`Field := QSqrt 2`). -/
structure Film where
  /-- The numbers of the film. -/
  Field : Type := Num
  /-- The operations on the numbers. -/
  [scalar : Scalar Field]
  /-- The floating-point values of the numbers, for the writer. -/
  [approx : Approx Field]
  /-- The equality of the numbers. -/
  [decEq : DecidableEq Field]
  /-- The name of its files. -/
  name : String
  /-- The film. -/
  scene : PILean.Scene Field
  /-- What the picture shows and what its marks mean. -/
  caption : String

attribute [instance] Film.scalar Film.approx Film.decEq

end TDCSGFigures.Films
