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
-- Film place: storyboard film "One more place" (central film of the front page).
-- It stands under the opening question, in the place of the figure "orbit-radius".
%%%

_Two overlapping disks can each be turned by a fifth of a full turn. Follow one point. Can it visit
infinitely many places?_

:::figure TDCSGFigures.orbitRadius (label := "orbit-radius") (alt := "Two closed disks about minus one and one whose radius grows from 1.5 to the critical radius, with the orbit of zero drawn as dots: 9 points at radii 1.5 and 1.9, then 71, 151 and 801 points, and at the critical radius its first 1000 points; each orbit keeps the points of the one before and gains new ones.")
All the places the point $`0` can reach when the two disks have radius $`r`. There are 9 of them at
$`r=1.5` and at $`r=1.9`, then 71 at $`r=1.95`, 151 at $`r=2.05` and 801 at $`r=2.1`. At
$`r=\sqrt{3+\varphi}\approx2.149` there are infinitely many, of which 1000 are drawn, the 801 of
$`r=2.1` among them. Larger disks keep every place that smaller ones reach.
:::

The answer depends on the size of the disks, and it changes at one exact radius,
$`\sqrt{3+\varphi}\approx2.149`, where $`\varphi=(1+\sqrt5)/2\approx1.618` is the golden ratio.
Below this radius every point has finitely many places. From it on, some point has infinitely
many. This site proves it, and every step of the proof has been checked by a computer.

The counts in the picture were computed in exact arithmetic, and they concern the one point $`0`.
That $`0` has infinitely many places at the last radius is proved in Lean
(`TDCSG.CriticalRadius.infinite_orbit_zero_five`), and so is the fact that larger disks keep every
place (`TDCSG.orbit_mono`). The theorem below speaks of all points at once.

*What a compound symmetry group is.* Draw two closed disks of radius $`r` in the plane, one centered
at $`-1` and one at $`1`. A _move_ turns everything inside one of the disks clockwise by a fifth of
a full turn, and leaves the rest of the plane where it is. A turn is a symmetry of the disk: it
carries the disk onto itself. It is not a symmetry of the plane, because it tears the picture along
the rim. Where the disks overlap, a move of one disk brings new points into the other, so the two
turns mix.

Do as many moves as you like, in any order, and look only at the result: where each point of the
plane has ended up. All the rearrangements of the plane that can be made in this way form the
_compound symmetry group_ of the two disks. “Group” means that doing one rearrangement after
another gives one from the collection again, and that each can be undone. “Compound” means that it
is put together from the symmetries of several pieces, here two disks. We write $`GG_5(r)` for this
group, and $`GG_n(r)` when the turns are by an $`n`th of a full turn.

Some of these groups are finite: however long you play, only finitely many rearrangements can
occur. For small disks this is always so. Two disks of radius less than $`1` do not even meet. The
_critical radius_ is where it ends: the greatest lower bound of the radii at which the group is
infinite.

*Main theorem.* For every real number $`r`, the group $`GG_5(r)` is finite if and only if
$`r<\sqrt{3+\varphi}`. In particular the critical radius of fivefold rotations is exactly
$`\sqrt{3+\varphi}\approx2.149`, and at the critical radius itself the group is already infinite.

The theorem is proved in Lean, a language in which a computer checks every step of a proof, with its
mathematical library Mathlib. The Lean names are `TDCSG.CriticalRadius.finite_GG_five_iff` and
`TDCSG.CriticalRadius.criticalRadius_five`. This site is a _blueprint_ of that proof: a written proof
whose numbered statements are linked to the Lean declarations that prove them.

*Why it is true.* The proof has two halves, which meet at the critical radius.

*From the critical radius on, the group is infinite.* A chord through $`0`, cut into three pieces,
just fits into the two disks when $`r=\sqrt{3+\varphi}`: its ends lie on the two rims. For each
piece there is a fixed list of moves that slides it along the chord. Together the three slides fill
the chord again, in a new order. Join the two ends of the chord, and this exchange is a turn of a
circle by an irrational part of a full turn. Such a turn, repeated, never brings a point back. So
$`0` reaches infinitely many places. In larger disks the same lists of moves still work. This is
{ref "chord"}[Chapter 2].

*Below the critical radius, the group is finite.* Instead of moving the point, hold it still and
move the picture. Draw it at half its size, so that the two centers are $`1` apart. The centers of
the disks then take a walk, in steps of length $`1`, inside a small circle around the point, of
radius $`r/2` ({ref "centers"}[Chapter 3]). Each step goes along one of five directions, forward or
backward, and five counters record the forward steps minus the backward steps in each direction;
the five counts name the center. Below the critical radius each counter has _walls_, values that a
walk can touch but not pass, unless it starts at the wall itself. The reason is again an overlap,
but not that of the two puzzle disks. A center can take a given step only if it lies in the small
circle and also in the same circle moved by that step. For a step that slants
up or down, the overlap of these two circles ends in a corner, and the corner stays short of a certain
line. A center beyond the line can only go back the way it came. In the half-size picture the
corner is at least $`(3+\varphi-r^2)/16` away from the line, and this margin vanishes at the
critical radius. Walls come again and again, above and below, because the golden ratio is
irrational ({ref "walls"}[Chapter 4]). So all five counters stay in a box whose size does not
depend on the point. Every point then has at most a certain number of places, the same number for
all points, and this makes the group finite ({ref "boxed-in"}[Chapter 5]).

:::figure TDCSGFigures.radiusLineInfinite (label := "radius-line-infinite") (inline := true) (links := TDCSGFigures.radiusLineInfinite_spec) (alt := "A line of radii with the critical radius R marked between 2 and 3. Above, the finite half ends in an open ring at R; below, the infinite half starts with a filled dot at R and is drawn thick.")
The radii $`r`, with the critical radius $`R=\sqrt{3+\varphi}` marked. The group $`GG_5(r)` is finite
for $`r<R`: the upper half-line ends in an open ring because $`R` does not belong to it. It is
infinite for $`r\ge R`: the lower half-line, drawn thick, starts with a filled dot because $`R` does.
:::

*What was known earlier.*

* The question comes from circle puzzles, and was discussed in the thread
  [Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
  of the Twisty Puzzles forum. The number $`\sqrt{3+\varphi}` for fifths is R. A. Hearn's, the
  argument there that the group is infinite at this radius is Enright's, and the closed form for
  order 10 is again Hearn's. All three are excerpted in D. Engel's
  [Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf), on page 98,
  pages 141 to 144 and page 168.
* R. A. Hearn, W. Kretschmer, T. Rokicki, B. Streeter and E. Vergo introduced the groups in
  [Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950). The paper proves that
  $`GG_5(r)` is infinite at $`r=\sqrt{3+\varphi}`, so the infinite half of the main theorem is
  not new. It also states, with the proof omitted for space, that the single word $`ab^{-1}`
  (turn the left disk, then turn the right disk back) behaves in the same way at this radius. It
  gives closed forms for the critical radii of orders 8, 10 and 12, which it does not prove, and
  numerical values for many other orders. A
  [Lean formalization of that paper](https://github.com/google-deepmind/formal-papers-2023) by
  others includes the infinite half for order 5.
* The closed forms for orders 8 and 12 were posted as candidates by the forum member benpuzzles in
  May and June 2022
  ([page 12](http://web.archive.org/web/20230429111335/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=550)
  and
  [page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)
  of the thread). In July 2023 benpuzzles also announced a proof that the group of order 10 is
  infinite at the expected radius
  ([page 14](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
  We have not found that proof in writing.
* Whether an infinite group must have a point with infinitely many places was called open in
  February 2022 by the forum member will\_57, who also suggested a first step
  ([page 11](http://web.archive.org/web/20230429111332/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=500)).
  The 2023 paper asks it too, and records the belief, without proof, that the group is infinite at
  the critical radius itself.
* For turns by a half, a third, a quarter or a sixth the group is finite at every radius. For fifths,
  and for every order from 7 on, it is infinite at some radius. The 2023 paper states this, and
  Jinny Wu's
  [thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) proves both
  directions.

*What is new here.* All of it is proved in Lean, except where Chapter 8 says otherwise.

* The finite half for fifths: $`GG_5(r)` is finite for every $`r<\sqrt{3+\varphi}`. With the known
  half this makes the critical radius exact.
* The exact critical radii of orders 8, 10 and 12: $`\sqrt{10-5\sqrt2}`, $`\sqrt{4-\varphi}` and
  $`\sqrt{40-22\sqrt3}`, both halves for each
  ({ref "infinite-orbits"}[Chapter 6] and {ref "walls-again"}[Chapter 7]).
* For two equal disks turning by the same fraction, the group is infinite exactly when some point
  has infinitely many places. If it is infinite at some radius, it is already infinite at the
  critical radius.
* Single lists of moves that never bring every point back, however often they are repeated. For
  fifths at the critical radius the list $`ab^{-1}` is the one that the 2023 paper announced; there
  the proof is new, not the statement.
* Further results on other orders and on larger radii, listed with their status and with the open
  problems in {ref "known"}[Chapter 8].

“New” means that our search found no earlier proof. The
{repoFile "notes/literature-critical-radii.md"}[literature note] says what was searched, what was
read and what was not.

*How to read this site.* No group theory is needed. Every term is explained before it is used, and
every statement comes with a reason in plain words. The complete proof is folded beneath the
statement; open it if you want it.

* {ref "disks"}[Chapter 1, Two disks]: the moves, words, places and the critical radius.
* {ref "chord"}[Chapter 2]: the chord that never repeats.
* {ref "centers"}[Chapter 3]: following the centers.
* {ref "walls"}[Chapter 4]: walls.
* {ref "boxed-in"}[Chapter 5]: boxed in, and the end of the proof.
* {ref "infinite-orbits"}[Chapter 6]: infinite orbits for orders 8, 10 and 12.
* {ref "walls-again"}[Chapter 7]: walls again, for the same orders.
* {ref "known"}[Chapter 8]: what else is known, and what is open.
* {ref "verification"}[Chapter 9]: checking the proof.

Two appendices follow. {ref "compound-symmetry"}[Compound symmetry in general] gives the general
construction, for any family of balls in any space with a distance, as the Lean library defines it.
{ref "reading-lean"}[A short guide to the Lean] explains the notation in the Lean panels to readers
new to Lean. After them, {ref "figure-theorems"}[Figures and their theorems] gives, for each figure
that has one, the Lean theorem that states what the figure draws. The dependency graph shows how the
numbered statements depend on each other, the summary lists the statements and their status, and the
page Figures lists every figure with its caption, the declaration that draws it and its theorem.

*How sure is each claim?* Every claim is of one of four kinds, and the text says which.

* *Proved in Lean.* The Lean name is given, or stands in the panel beside the numbered statement.
* *Proved on paper.* There is a written proof, which no computer has checked.
* *Numerical.* A computation in rounded numbers suggests it. It is not a proof.
* *Known earlier.* The source is linked.

*How to check it.* A short challenge file states the theorem using Mathlib alone, with its own
definitions of the two moves and of the number $`\sqrt{3+(1+\sqrt5)/2}`. Lake Comparator checks
that the library proves exactly this statement and replays the proof with the Lean kernel,
allowing only the standard axioms. {ref "verification"}[Chapter 9] describes the check and how to
run it, and every published version of this site links its commit to the run that checked it. The
{repoFile "notes/proofs/sharp-lower-bound-n5-pentagrid.md"}[integer-coordinate proof] is the written
proof of the finite half for fifths.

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
