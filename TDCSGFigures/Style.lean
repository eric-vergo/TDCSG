/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Fable 5.2, OpenAI GPT-6.3 Astra
-/
import PILean

/-!
# The house style of the figures

The figures are diagrammatic: disks are outlines, the lens where two disks overlap is a filled
region of its own, the pieces of a chord have distinct colours with their labels beside them, and
every point, disk, centre, radius and region carries a label.

Colours are named roles of the style (`PILean.PlaneRole`), each with a light and a dark value, so
that a page in its dark theme shows the dark values, not an inverted picture. The left disk and
everything that belongs to it (its centre, its radius, the points on its circle, the weight-zero
labels) take the role `left`; the right disk and what belongs to it take `right`. The two are blue
and rust; the light values are darkened enough for labels on white and on the tint of the lens, the
dark values lightened for the dark page. The style keeps PILean's default light colours
(`Style.light`) beside its roles, so it has a dark twin (`Style.darkTwin?`) and inline pictures
follow the page's theme.

Each object has one colour in every figure: the left disk and the weight-zero labels blue, the
right disk and the weight-one labels vermilion, the lens violet, the window (the disk `|w - x| ≤
r/2` of the finite half and the window tests of the lens estimate) dark slate, the good levels
bluish green.

## Main definitions

* `houseStyle`, the role names `leftRole`, `rightRole`, `lensRole`, `pieceRole`.
* `partTwoStyle`, with the roles `windowRole` and `goodRole` of the figures of the finite half.
* `radiusStyle`, with the roles `finiteRole` and `infiniteRole` of the radius line.
* `figureWidth`, `narrowWidth`: the page widths of a figure and of its narrow rendition.
* `motionPacing`: the timing of the animations.
-/

namespace TDCSGFigures

open PILean PILean.Plane

/-- The role of the left disk and of everything that belongs to it. -/
def leftRole : String := "left"

/-- The role of the right disk and of everything that belongs to it. -/
def rightRole : String := "right"

/-- The role of the lens, the intersection of the two disks. -/
def lensRole : String := "lens"

/-- The role of the piece of the chord that word `i` (1, 2 or 3) moves. -/
def pieceRole (i : Nat) : String := s!"piece{i}"

/-- The roles of the house style with their light and dark colours. -/
def roles : Array PlaneRole := #[
  -- A deep blue for labels on the lens and a lighter blue on the dark
  -- page.
  ⟨leftRole, ⟨50, 101, 121, 255⟩, ⟨133, 190, 209, 255⟩⟩,
  -- Rust for the right disk, lightened on the dark page.
  ⟨rightRole, ⟨150, 83, 56, 255⟩, ⟨238, 172, 131, 255⟩⟩,
  -- A violet for the region the two disks share.
  ⟨lensRole, ⟨104, 84, 164, 255⟩, ⟨190, 172, 240, 255⟩⟩,
  -- The pieces of the three words: bluish green, ochre and reddish purple.
  ⟨pieceRole 1, ⟨18, 102, 84, 255⟩, ⟨134, 216, 185, 255⟩⟩,
  ⟨pieceRole 2, ⟨120, 92, 0, 255⟩, ⟨226, 192, 72, 255⟩⟩,
  ⟨pieceRole 3, ⟨145, 55, 107, 255⟩, ⟨236, 140, 200, 255⟩⟩]

/-- The house style: PILean's light colours with the roles above, lines of 2 pixels, markers of
radius 4 with a halo of 2, labels of 15 pixels in PILean's built-in lettering (SVG shows them in
the page's sans-serif font). The labels are plain text with Unicode symbols, not LaTeX, which
PILean's default engine would read. -/
def houseStyle : Style :=
  { Style.light with
    text := .lettering
    plane := { PlaneStyle.light with
      lineWidth := 2, markerRadius := 4, markerRing := 2, labelSize := 15, roles } }

/-- The width of a figure's page, in pixels: about the width of the text column. -/
def figureWidth : Float := 600

/-- The width of a figure's narrow rendition, for screens up to 560 pixels wide. -/
def narrowWidth : Float := 340

/-- The timing of the animations: a turn in 1.6 s, eased in and out (`spline 0.45 0 0.55 1`);
each key held 0.9 s, the first 2 s and the last 2.5 s; a mark that only appears or vanishes fading
in 0.4 s; the loop closed by a crossfade of 0.4 s. -/
def motionPacing : PILean.Anim.Pacing :=
  { turn := 1.6, fade := 0.4, hold := 0.9, firstHold := 2, lastHold := 2.5,
    easing := .spline 0.45 0 0.55 1, seam := .crossfade 0.4 }

/-! ### Roles of the figures of the finite half -/

/-- The role of the window, the closed disk of radius `r/2` about the window centre `x`, and of
the window centre. -/
def windowRole : String := "window"

/-- The role of a good level: the good phases of a level plot and the walls the confinement proof
uses. -/
def goodRole : String := "good"

/-- The roles of the figures of the finite half with their light and dark colours. -/
def partTwoRoles : Array PlaneRole := #[
  -- A dark slate for the window, apart from the grey of inactive elements (the style's faint
  -- colour); lightened on the dark page.
  ⟨windowRole, ⟨52, 72, 84, 255⟩, ⟨168, 190, 204, 255⟩⟩,
  -- Okabe–Ito bluish green, darkened for labels on white; lightened on the dark page.
  ⟨goodRole, ⟨0, 116, 88, 255⟩, ⟨88, 212, 170, 255⟩⟩]

/-- The house style with the roles of the finite half added. -/
def partTwoStyle : Style :=
  { houseStyle with plane := { houseStyle.plane with roles := roles ++ partTwoRoles } }

end TDCSGFigures

/-! ### The roles of the radius line -/

namespace TDCSGFigures

open PILean PILean.Plane

/-- The role of the radii at which `GG₅(r)` is finite. -/
def finiteRole : String := "finite"

/-- The role of the radii at which `GG₅(r)` is infinite. -/
def infiniteRole : String := "infinite"

/-- The roles of the radius line with their light and dark colours: a dark teal for the finite
radii, a brick red for the infinite ones (apart in lightness as well as in hue). -/
def radiusRoles : Array PlaneRole := #[
  ⟨finiteRole, ⟨0, 102, 112, 255⟩, ⟨96, 204, 214, 255⟩⟩,
  ⟨infiniteRole, ⟨178, 34, 34, 255⟩, ⟨250, 138, 128, 255⟩⟩]

/-- The house style with the roles of the radius line. -/
def radiusStyle : Style :=
  { houseStyle with plane := { houseStyle.plane with roles := roles ++ radiusRoles } }

end TDCSGFigures
