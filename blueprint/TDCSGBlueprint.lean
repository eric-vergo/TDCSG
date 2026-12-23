/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude
-/
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import PILeanVerso
import TDCSGFigures
import TDCSGBlueprint.TwoDisks
import TDCSGBlueprint.Chord
import TDCSGBlueprint.Centers
import TDCSGBlueprint.Walls
import TDCSGBlueprint.BoxedIn
import TDCSGBlueprint.InfiniteOrbits
import TDCSGBlueprint.WallsAgain
import TDCSGBlueprint.Known
import TDCSGBlueprint.Verification
import TDCSGBlueprint.CompoundSymmetry
import TDCSGBlueprint.ReadingLean
import TDCSGFigureTheorems

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

#doc (Manual) "On the Critical Radii of Two-Disk Compound Symmetry Groups" =>

%%%
authors := ["Eric Vergo", "OpenAI GPT-6.2 Astra", "Claude"]
-- Film "One more place" (notes/storyboards.md, Front page): `one-more-place`.
%%%

_Two overlapping disks can each be turned by a fifth of a full turn. Follow one point. Can it visit
infinitely many places?_

:::figure TDCSGFigures.FilmFigures.oneMorePlace (label := "one-more-place") (alt := "Two overlapping disks that can turn by fifths, and a point in the middle. At the radius 1.5 the turns bring it to 9 places. As the disks grow the places become 71, 151 and 801, and at about 2.149 they keep coming without end. A line of the radii below shows where the finite part ends.")
_One more place._ The places of the point $`0`, the middle of the picture. New places are ochre; earlier
ones have the color of the text. At the first four radii all places are drawn, computed exactly. At the
last one, the critical radius, only the first of infinitely many are drawn, 2375 in all; the number above
the disks counts what is drawn until then. The line of radii below shows the finite part thin and the
infinite part thick, with the critical radius in the infinite part.
:::

The answer changes at one exact radius, $`\sqrt{3+\varphi}`, where $`\varphi=(1+\sqrt5)/2\approx1.618`
is the golden ratio. Below it every point has finitely many places. From it on, some point has
infinitely many.

*The puzzle.* Draw two closed disks of radius $`r` in the plane, one centered at $`-1` and one at
$`1`. A _move_ turns everything inside one disk clockwise by a fifth of a full turn, and leaves the
rest of the plane where it is. Where the disks overlap, a move of one disk brings new points into
the other.

Make any number of moves, in any order, and look only at where each point has ended up. All these
rearrangements form the _compound symmetry group_ of the two disks, written $`GG_5(r)`. When the
turns are by an $`n`th of a full turn, we write $`GG_n(r)` and call $`n` the _order_.

For small disks the group is finite: only finitely many rearrangements occur. The _critical
radius_ is where this ends: the greatest lower bound of the radii at which the group is infinite.
(For orders 2, 3, 4 and 6 it never ends; known, see {ref "orders-always-finite"}[Chapter 6].)

*Main theorem.* For every real number $`r`, the group $`GG_5(r)` is finite if and only if
$`r<\sqrt{3+\varphi}`. So the critical radius of fivefold rotations is exactly
$`\sqrt{3+\varphi}\approx2.149`, and there the group is already infinite. Proved in Lean, a language
in which a computer checks every step of a proof: `TDCSG.CriticalRadius.finite_GG_five_iff`,
`TDCSG.CriticalRadius.criticalRadius_five`.

:::figure TDCSGFigures.radiusLineInfinite (label := "radius-line-infinite") (inline := true) (links := TDCSGFigures.radiusLineInfinite_full) (alt := "A line of radii with R marked between 2 and 3. Above it, the finite half ends in an open ring at R; below it, the thick infinite half starts with a filled dot at R.")
With $`R=\sqrt{3+\varphi}`, the group $`GG_5(r)` is finite for $`r<R` (above; the open ring leaves
$`R` out) and infinite for $`r\ge R` (below, thick; the filled dot includes $`R`).
:::

*Why it is true.* The proof has two halves, infinite and finite.

*From the critical radius on, the group is infinite.* At $`r=\sqrt{3+\varphi}` a certain chord
through $`0` just fits into the two disks. Cut it into three pieces. For each piece, a fixed list of
moves slides it along the chord, and the three slides fill the chord again, in a new order. Join the
two ends of the chord, and this exchange is a turn of a circle by an irrational part of a full turn.
Repeated, it never brings a point back: $`0` reaches infinitely many places. In larger disks the
same moves still work ({ref "chord"}[Chapter 2]).

*Below the critical radius, the group is finite.* Hold the point still and move the picture, drawn
at half its size. The centers of the disks take a walk, in steps of length $`1`, inside a
circle of radius $`r/2` around the point ({ref "centers"}[Chapter 3]). Each step goes forward or
backward along one of five directions. For each direction a counter records the forward steps minus
the backward steps; the five counters name the center. Below the critical radius each counter has
_walls_: values that a walk can touch but not pass. A step past a wall, if there is one, has a _dead
end_ on one side: a center whose only step goes back the way it came. Only a walk that starts there
gets across ({ref "walls"}[Chapter 4]). Walls on both sides keep all five counters in a box of one
size for all points. So one bound on the number of places holds for every point, and that makes the
group finite ({ref "boxed-in"}[Chapter 5]).

*What was known.* The question comes from circle puzzles. For fifths, the number $`\sqrt{3+\varphi}`
is R. A. Hearn's, and an argument that the group is infinite there is Brandon Enright's, both from a
[thread](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
of the Twisty Puzzles forum, excerpted in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf). R. A. Hearn, W.
Kretschmer, T. Rokicki, B. Streeter and E. Vergo introduced the groups in
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950) (2023) and proved that
$`GG_5(r)` is infinite at this radius. So the infinite half is not new. Jinny Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) and Google
DeepMind's [Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of the paper
prove it too.

The 2023 paper gives the values below for orders 8, 10 and 12, without proving that they are
the critical radii. The one for order 10 is Hearn's. On the forum, benpuzzles posted the other two
as candidates and announced a proof of the infinite half for order 10, which we have not found in
writing; in 2022 will\_57 called it open whether an infinite group must have a point with infinitely
many places. The side remarks of Chapters 2, 6 and 7 give details and links.

*What is new.* Our search ({repoFile "notes/literature-critical-radii.md"}[literature note]) found no
earlier written proof of these. All are proved in Lean unless Chapter 8 says otherwise.

* The finite half for fifths, which makes the critical radius exact.
* The exact critical radii of orders 8, 10 and 12: $`\sqrt{10-5\sqrt2}`, $`\sqrt{4-\varphi}` and
  $`\sqrt{40-22\sqrt3}` ({ref "infinite-orbits"}[Chapter 6] and {ref "walls-again"}[Chapter 7]).
* For two equal disks of the same order, the group is infinite exactly when some point has infinitely
  many places. If it is infinite at some radius, it is so already at the critical radius (Chapter 7).
* Single lists of moves that never bring every point back, however often repeated. For fifths at the
  critical radius the 2023 paper announced one, with the proof omitted; there only the proof is new.
* Further results on other orders and larger radii ({ref "known"}[Chapter 8], with open problems).

*How to read this site.* Start with {ref "disks"}[Chapter 1]. No group theory is needed. Under a
statement, _Proof_ opens its complete proof and _Lean_ the formal version. Claims are marked _proved in Lean_, _proved on paper_ (not
checked by computer), _numerical_ (computed, not proved) or _known_ (with a source).
{ref "verification"}[Chapter 9] says what the computer has checked.

At the end stand {ref "compound-symmetry"}[Compound symmetry in general],
{ref "reading-lean"}[A short guide to the Lean] and
{ref "figure-theorems"}[Figures and their theorems].

*Side remark.* The counts in {figref "one-more-place"}[] were computed in exact arithmetic. Proved in Lean:
$`0` has infinitely many places at the critical radius, and larger disks keep every place
(`TDCSG.CriticalRadius.infinite_orbit_zero_five`, `TDCSG.orbit_mono`).

{include 0 TDCSGBlueprint.TwoDisks}
{include 0 TDCSGBlueprint.Chord}
{include 0 TDCSGBlueprint.Centers}
{include 0 TDCSGBlueprint.Walls}
{include 0 TDCSGBlueprint.BoxedIn}
{include 0 TDCSGBlueprint.InfiniteOrbits}
{include 0 TDCSGBlueprint.WallsAgain}
{include 0 TDCSGBlueprint.Known}
{include 0 TDCSGBlueprint.Verification}
{include 0 TDCSGBlueprint.CompoundSymmetry}
{include 0 TDCSGBlueprint.ReadingLean}
{include 0 TDCSGFigureTheorems}

{blueprint_graph}

{blueprint_summary}

{figure_list}
