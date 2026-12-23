/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigureTheorems
import TDCSG.CriticalRadius.Five
import TDCSGBlueprint.TwoDisks

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Boxed in" =>

%%%
tag := "boxed-in"
htmlSplit := .never
%%%

_One wall can stop a walk. Can walls stop every walk?_

Chapter 3 turned the journey of a point into a walk of centers, each with a label of five counters. {ref "walls"}[Chapter 4] found walls among the
floors of a counter. On a wall every stair going up, if there is any, has a dead end at one of its two ends. Below the critical radius
$`R=\sqrt{3+\varphi}\approx2.149` every counter has walls above and below.

Now they close a box around the walk, the same box for every point, with finitely many labels in it.

# A long walk

%%%
tag := "boxed-in-long-walk"
number := false
-- Film place: chapter 5, central film "Running out of room", at r = 2.13, x = 1/5. The figure walkToLeaf shows its steps 1 to 4.
%%%

Take the radius $`r=2.13` of Chapter 3 again, and another point, $`z=-0.6`. The window's center is now $`x=1/5`, and the walk is much
longer than the one there.

:::figure TDCSGFigures.Confinement.walkToLeaf (label := "walk-to-leaf") (alt := "A circle walks a path of labels inside a circular window. Its last step reaches the label n at the window's edge; the other candidates of n appear outside the window, and the circle steps back.")
A walk in the center graph at $`r=2.13`, $`x=1/5`. The circle marks the walk; dots are left centers, squares right centers.
After $`13` steps the counter $`n_2` has gone from $`0` down to $`-4`. The next step goes down to the wall $`-5`, to the label
$`n=(0,3,-5,4,-2)` at the window's edge. The other places $`n+e_k`, $`k\ne2` (open rings), lie outside the
window: $`n` is a dead end, and the walk can only step back to $`n+e_2`.
:::

Now follow every walk from $`0` at once. New centers appear for $`23` steps, then no more: $`131` centers,
joined by $`144` edges. No list of turns can take the point $`z=-0.6` to another center.

Did the walls do all this? No. Only two of the edges are stairs at a wall: the one we have just seen, and its mirror image at the
floor $`-5` of $`n_3`. _(Proved in Lean or decided exactly: {ref "boxed-in-remarks"}[side remarks].)_ For this point the window
simply has no more connected places. But a search settles one point at a time, and there are infinitely many. The walls give one bound for all of
them.

# Touch, but not pass

%%%
tag := "boxed-in-one-step"
number := false
-- Film place: chapter 5, second film "The box", steps 1 and 2.
%%%

Take one counter, with a wall below the start and a wall above. To pass a wall, the walk must take a stair with a dead end at one of its ends.
If the dead end is on the far side, the walk steps into it and must come back the same way. If it is on the near side, the walk already stands in it.
Then it came in by the only edge there is, that very stair, so it had already been beyond the wall, unless it started there.

This holds for any graph. Its dots are its _vertices_, and a dead end,
a vertex with only one neighbor, is a _leaf_. In the statement, $`S` is the set between the walls and $`s` is the start. The condition on the
neighbors of $`s` keeps the walk from beginning with a stair at a wall.

:::lemma_ "one_step" (lean := "SimpleGraph.Reachable.mem_or_exists_adj_of_leaf")
In a simple graph, let $`S` be a set of vertices that contains a vertex $`s` and all its
neighbors. Suppose that every edge from $`u\in S` to $`v\notin S` has a leaf endpoint: $`v` is
the only neighbor of $`u`, or $`u` is the only neighbor of $`v`. Then every vertex reachable
from $`s` lies in $`S` or is adjacent to a vertex of $`S`.
:::

:::proof "one_step"
Call a vertex of $`S` anchored if it is $`s` or has a neighbor in $`S`. We show that along a walk from $`s`
every vertex in $`S` is anchored, and every vertex outside $`S` is a leaf whose only neighbor is an anchored vertex of $`S`.

The first vertex $`s` is anchored. Suppose the walk steps from an anchored $`u` to $`v`. If $`v\in S`, then $`v` has the neighbor $`u` in $`S` and is anchored.
If $`v\notin S`, then $`u\ne s`, since all
neighbors of $`s` lie in $`S`. So $`u` has a neighbor in $`S`, which differs from $`v`, and the
hypothesis makes $`u` the only neighbor of $`v`. The next step, if there is one, returns to the anchored vertex
$`u`. Hence every vertex of the walk lies in $`S` or is a leaf hanging off a vertex of $`S`.
:::

For us, the walls are a floor $`lo` below and a floor $`hi` above. The bad stairs of a wall go *up* from
it, so we take the floors $`lo+1,\ldots,hi`. The labels on them form a _slab_, our $`S`. A step changes one counter by one, so it can leave the slab only by a stair at $`lo` or at $`hi`.

:::lemma_ "slab_crossing" (lean := "TDCSG.Five.leaf_of_crossing") (uses := "active_graph, good_level, terminal_crossing")
Let $`0\le r<R`, and let the floors $`lo` and $`hi` of the counter $`j` be walls. Every edge of the
center graph from a label $`n` with $`lo<n_j\le hi` to a label outside this slab has a leaf
endpoint.
:::

:::proof "slab_crossing" (lean := "TDCSG.Five.isGoodLevel_of_crossing, TDCSG.Five.leaf_of_isGoodLevel")
An edge joins a weight-zero label $`m` to $`m+e_k`, so it changes only the counter $`k`, by
one. To leave the slab it must have $`k=j` and $`m_j\in\{lo,hi\}`, a wall. The lemma on crossings at a wall,
{bpref "terminal_crossing"}[], then removes every other neighbor of one endpoint.
:::

So a walk that starts well between the walls gets at most one floor out on each side, to $`lo` or $`hi+1`.

# The box

%%%
tag := "confinement"
number := false
-- Film place: chapter 5, second film "The box", steps 3 and 4.
%%%

Do this for all five counters. The walk starts at $`0` or at $`e_0`, so after the first step every counter is on a floor from $`-1` to
$`1`. We take the lower wall at floor $`-3` or below and the upper wall at floor $`3` or above, out of reach of the first step.

By {bpref "all_walls"}[] there is a number $`K`, depending only on the radius, such that
every stretch of $`2K+1` floors contains a wall, for every counter and every point. So one bound on their distance serves all points.

:::theorem "label_box" (lean := "TDCSG.Five.exists_abs_le_of_centerReach") (uses := "all_walls, slab_crossing, one_step")
Let $`0\le r<R`. There is a bound $`D` such that, for every window center $`x`, every label
reachable in the center graph has all counters of absolute value at most $`D`.
:::

:::proof "label_box" (lean := "TDCSG.Five.abs_sub_le_one_of_adj")
Take $`K` from the recurrence of walls. For the counter $`j`, choose a wall $`lo`
within $`K` of $`-K-3` and a wall $`hi` within $`K` of $`K+3`. Then $`-2K-3\le lo\le-3` and $`3\le hi\le2K+3`. Adjacent labels differ by
at most one in each counter, so the starting label, $`0` or $`e_0`, and its neighbors lie in
the slab $`lo<n_j\le hi`. By the two preceding lemmas, every reachable label lies in the slab or
next to it. Hence $`lo\le n_j\le hi+1`, so $`|n_j|\le 2K+4`, and $`D=2K+4` is a bound.
:::

Here is the box for a smaller example, the point $`z=0` at $`r=1.95`.

:::figure TDCSGFigures.Confinement.componentOfZero (label := "component-of-zero") (links := TDCSGFigures.Confinement.componentOfZero_full) (alt := "Labels inside a circular window appear layer by layer, by their distance from the label 0, until eighteen labels, dots and squares, joined by edges into a star-shaped pattern fill the window.")
All $`18` labels that can be reached from $`0` for $`x=1/2` and $`r=1.95`, each
at its place $`P(n)` in the window: dots for weight zero, squares for weight one. They appear by their distance
from $`0` in the graph: 1, 3, 4, 4, 4 and 2 labels at distances 0 to 5.
Segments that merely cross do not meet in the graph.
:::

:::figure TDCSGFigures.coordinateBox (label := "coordinate-box") (inline := true) (links := TDCSGFigures.coordinateBox_full) (alt := "Five horizontal rows, one per counter, with open rings for walls and dots for the values reached by the component of zero.")
The same $`18` labels taken apart into their five counters. The rings mark the nearest walls $`lo\le-3` and $`hi\ge3`;
every dot is at $`-1`, $`0` or $`1`.
:::

A label is one choice in every row. With counters from $`-D` to $`D` there are at most $`(2D+1)^5` labels.

# From the box to the group

%%%
tag := "boxed-in-finite"
number := false
%%%

By {bpref "words_walks"}[], a label, one of five directions and one of two disks determine a place of the point. So every point has at
most $`10(2D+1)^5` places in the disks, the same bound for all points. A point outside both disks has one place, its own.

By {bpref "two_disk_finite"}[] of Chapter 1, one bound on the places of all points makes the group finite. We need this in a form where
one finite list $`T` describes the places of every point.

:::lemma_ "box_finite" (lean := "TDCSG.finite_of_orbit_subset_insert_image") (uses := "group_orbit, two_disk_finite")
Let $`T` be a finite set, and for each point $`z` let $`f_z` be a map from $`T` to the plane. If
the orbit of every point $`z` lies in $`\{z\}\cup f_z(T)`, then $`GG_5(r)` is finite. The Lean
lemma holds for the two-disk group of any orders and radii.
:::

:::proof "box_finite"
Every orbit then has at most $`|T|+1` points, and by {bpref "two_disk_finite"}[] uniformly bounded orbits make the group
finite.
:::

For us, $`T` consists of all choices of a disk, a direction and a label from the box.

:::theorem "subcritical" (lean := "TDCSG.Five.finite_GG_of_lt") (uses := "label_box, words_walks, box_finite, two_disk_support, disjoint_disks")
The group $`GG_5(r)` is finite for every $`r<R`.
:::

:::proof "subcritical"
For $`r<0` the group is finite by the case of radii below one, {bpref "disjoint_disks"}[]. For $`0\le r<R` take the bound
$`D` of the label box. Let $`T` consist of the triples $`(c,j,n)` with $`c=\pm1`, a direction
$`j` and a label $`n` with $`|n_k|\le D` for every $`k`, and put $`f_z(c,j,n)=c+2((z+1)/2-P(n))/\zeta^j`. A
point outside both disks is fixed by the whole group, by {bpref "two_disk_support"}[]. A point inside one disk keeps its whole
orbit inside the two disks, and the passage from words to walks writes each orbit point as $`f_z` of a triple
whose label is reachable and hence lies in the box. So the orbit of every point $`z` lies in $`\{z\}\cup f_z(T)`, and
{bpref "box_finite"}[] applies.
:::

:::figure TDCSGFigures.radiusLineFinite (label := "radius-line-finite") (inline := true) (links := TDCSGFigures.radiusLineFinite_full) (alt := "A line of radii. Above, the finite half, drawn thick, ends in an open ring at R; below, the infinite half starts with a filled dot at R.")
The finite half $`r<R`, drawn thick, stops short of $`R` (open ring). The infinite half $`r\ge R`, below it, contains $`R` (filled dot).
:::

# The critical radius

%%%
tag := "main-theorem"
number := false
%%%

{ref "chord"}[Chapter 2] showed that $`GG_5(r)` is
infinite for every $`r\ge R`. The two halves are the {bpref "critical_radius_five"}[main theorem] of
Chapter 1: $`GG_5(r)` is finite if and only if $`r<R`, and the critical radius of order five is
exactly $`R=\sqrt{3+\varphi}`.

:::proof "critical_radius_five" (uses := "subcritical, threshold_infinite, critical_radius_of_iff")
Let $`r` be real. If $`r<R`, the group $`GG_5(r)` is finite by the
{bpref "subcritical"}[finite half]. If $`r\ge R`, it is infinite by the
{bpref "threshold_infinite"}[infinite half], so it is not finite. This is the equivalence. The
radii with an infinite group are then exactly the closed half-line $`[R,\infty)`, whose infimum
is $`R`, so the critical radius is $`R`.
:::

:::figure TDCSGFigures.radiusThreshold (label := "threshold-classification") (inline := true) (links := TDCSGFigures.radiusThreshold_full) (alt := "Two half-lines meet at R, the finite one at an open ring, the infinite one at a filled dot.")
For each $`r<R`, one box bounds the orbits of all points.
At $`R`, three words already give the point $`0` an infinite orbit.
:::

:::corollary "five_corollaries" (lean := "TDCSG.CriticalRadius.sSup_setOf_finite_GG_five, TDCSG.CriticalRadius.infinite_GG_five, TDCSG.CriticalRadius.infinite_orbit_zero_five") (uses := "critical_radius_five, threshold_infinite")
The supremum of the radii $`r` at which $`GG_5(r)` is finite is $`R`. For every $`r\ge R`,
the critical radius included, the group $`GG_5(r)` is infinite and the orbit of zero is infinite.
:::

:::proof "five_corollaries"
By the main theorem the radii with a finite group form the open half-line $`(-\infty,R)`, whose
supremum is $`R`. The other two statements are the infinite half.
:::

*What was known.* The number $`\sqrt{3+\varphi}`, and an argument that the group is infinite there, appeared first in the thread
[Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
of the Twisty Puzzles forum. Both are excerpted in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf) of 2019. The
[2023 paper](https://arxiv.org/abs/2302.12950) by Hearn, Kretschmer, Rokicki, Streeter and Vergo introduced the two-disk groups and proves that the group is infinite at this radius, so
the critical radius is at most $`\sqrt{3+\varphi}`. In June 2022 the forum member will\_57 wrote that, as far as they knew, finiteness below the radius could not be
proved even for fifths
([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)
of the thread). The finite half is proved here, and we know of no earlier proof.

# Side remarks

%%%
tag := "boxed-in-remarks"
number := false
-- Still place: chapter 5, "Labels and places" (still), beside the first remark.
%%%

*Places of the long walk.* The $`131` labels give $`511` places of the point $`z=-0.6`. Each label accounts for five, and
each edge glues two of them together: $`5\cdot131-144=511`. That no others agree is a count in rounded numbers. _(Numerical.)_

*The long walk, checked.* Lean has proved the dead end $`(0,3,-5,4,-2)`, $`14` steps from $`0`
(`TDCSGExamples.long_leaf_adj_iff`, `TDCSGExamples.long_dist_leaf`), the $`23` steps
(`TDCSGExamples.long_dist_le`), the $`131` centers (`TDCSGExamples.long_ncard`) and the two stairs at a wall
(`TDCSGExamples.long_goodCrossing_iff`). {ref "centers-remarks"}[Decided exactly] are the path, the new centers at each step and the edges
(`TDCSGFigures.Examples.long_path`, `TDCSGFigures.Examples.long_layers`, `TDCSGFigures.Examples.long_component`), and the least and greatest values of the counters: $`[-6,1]`,
$`[-3,6]`, $`[-5,4]`, $`[-5,4]`, $`[-3,6]` for $`n_0` to $`n_4` (`TDCSGFigures.Examples.long_extent`). The pictures of
{figref "walk-to-leaf"}[] at which the circle rests are stated by `TDCSGFigures.Confinement.walkToLeaf_spec`, the layers of
{figref "component-of-zero"}[] by `TDCSGFigures.Confinement.componentOfZero_keys`; the movement in between is illustration.

*Its walls.* The nearest walls at floor $`-3` or below and at floor $`3` or above are
$`-87` and $`57` for $`n_0`, $`-16` and $`128` for $`n_1` and $`n_4`, and $`-5` and $`139` for $`n_2` and $`n_3`. Lean has proved that they are walls
(`TDCSGExamples.long_isGoodLevel_walls`); that none is nearer is decided exactly (`TDCSGFigures.Examples.long_walls`). The counter $`n_0` has one more wall at floor $`2`,
the nearest one above the floors it takes; this too is decided exactly (`TDCSGFigures.Films.Box.floor_two_isWall`).

*Walks that use no stair at a wall.* For $`r\le4-\sqrt{15-7\varphi}\approx2.083` no stair fits at a wall at all. _(Proved on paper: {ref "walls-remarks"}[Chapter 4].)_ Closer to $`R` there are examples too: at $`r=2.12`, $`x=0.472`, one can reach
$`440` labels from $`0`, and no edge between them is a stair at a wall. _(Numerical.)_

*The main theorem in Lean* is `TDCSG.CriticalRadius.finite_GG_five_iff`, with the critical radius in `TDCSG.CriticalRadius.criticalRadius_five`.

*An explicit bound.* The proof above obtains the bound from density and compactness, without a value. The note
{repoFile "notes/proofs/sharp-lower-bound-n5-pentagrid.md"}[Integer coordinate barriers for the fivefold disk rotations]
gives one: for $`0\le r<R` and $`\delta=R^2-r^2`, there is an $`M\le16\sqrt5/\delta` such that every $`M` consecutive floors contain a wall (Lemma 4), and every orbit has at
most $`1+10(2M+7)^5` points (Section 4). In Lean: `TDCSG.Five.exists_fib_isGoodLevel` and
`TDCSG.Five.exists_fib_encard_orbit_le`.
