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

Chapter 3 turned the journey of a point into a walk of centers, each with a label of five counters. {ref "walls"}[Chapter 4] found walls: certain
floors of a counter. We need one property of them. Every stair up from a wall, if there is any, has a dead end at one of its two ends. Below the critical radius
$`R=\sqrt{3+\varphi}\approx2.149` every counter has walls, above and below, again and again.

In this chapter the walls close a box around the walk. The box is the same for every point, and it holds
finitely many labels. That proves the finite half of the main theorem. At the end we join it to the infinite half from {ref "chord"}[Chapter 2].

# A long walk

%%%
tag := "boxed-in-long-walk"
number := false
-- Film place: chapter 5, central film "Running out of room", at r = 2.13, x = 1/5. The figure walkToLeaf shows its steps 1 to 4.
%%%

Keep the radius $`r=2.13` and take another point, $`z=-0.6`. The window's center is now $`x=1/5`. This point has a much longer journey than the
one of Chapter 3.

Go from $`0` through the labels
$`(0,1,0,0,0)`, $`(0,1,-1,0,0)`, $`(0,1,-1,1,0)` and on, one counter at a time. After $`13` steps we are at $`(0,3,-4,4,-2)`. The third counter,
$`n_2`, has gone from $`0` down to $`-4`. The floor $`-5` below it is a wall. The next step goes down to it, to the label $`(0,3,-5,4,-2)` close to the edge of the window. The four other steps from there
all leave the window. The walk has touched the wall, and it has to turn back.

:::figure TDCSGFigures.Confinement.walkToLeaf (label := "walk-to-leaf") (alt := "A circle walks a path of labels inside a circular window, one step at a time, the edges and labels appearing as it reaches them. Its last step reaches the label n on the window's edge; the other candidates of n appear outside the window, and the circle steps back.")
A walk in the center graph at $`r=2.13`, $`x=1/5`, one step at a time: a circle marks where the walk is, and each edge and label appears as it
is reached (dots for left centers, squares for right centers). It lowers the counter $`n_2` from
$`0` to $`-4`, then takes the stair down to the wall $`-5`, to the label $`n=(0,3,-5,4,-2)` at the window's
edge. The other places $`n+e_k`, $`k\ne2`, lie outside the window (open rings at the ends of
dashed spokes), so $`n` is a dead end and the walk can only step back to $`n+e_2`.
:::

Now follow every possible walk from $`0` at once. New centers appear for $`23` steps, and then there are no more. There are $`131` centers, $`67` left ones and
$`64` right ones, joined by $`144` edges. No list of turns, however long, can take the point $`z=-0.6` to another center.

Lean has proved for this example that the label $`(0,3,-5,4,-2)` is a dead end and is $`14` steps from $`0`
(`TDCSGExamples.long_leaf_adj_iff`, `TDCSGExamples.long_dist_leaf`), that no center is more than $`23` steps from $`0`
(`TDCSGExamples.long_dist_le`), and that there are $`131` centers (`TDCSGExamples.long_ncard`). The path, the number of new centers at each step, the split into $`67` and $`64`, and the number of edges are
decided exactly (`TDCSGFigures.Examples.long_path`, `TDCSGFigures.Examples.long_layers`, `TDCSGFigures.Examples.long_component`; the
{ref "centers-remarks"}[side remarks of Chapter 3] say how the two kinds of names differ). So are the least and the greatest value of each counter (`TDCSGFigures.Examples.long_extent`):

* $`n_0` runs from $`-6` to $`1`,
* $`n_1` runs from $`-3` to $`6`,
* $`n_2` runs from $`-5` to $`4`,
* $`n_3` runs from $`-5` to $`4`,
* $`n_4` runs from $`-3` to $`6`.

Did the walls do all this? No. Of the $`144` edges, only two are stairs at a wall: one at the floor $`-5` of $`n_2`, which we have just used, and its mirror image at the
floor $`-5` of $`n_3` (`TDCSGExamples.long_goodCrossing_iff`). Most other walls are far away and no walk comes near them. For this point the window simply has no more connected places.

The walls matter for another reason. A search settles one point at a time, and there are infinitely many points. The walls give one bound for all of
them.

# Touch, but not pass

%%%
tag := "boxed-in-one-step"
number := false
-- Film place: chapter 5, second film "The box", steps 1 and 2.
%%%

Take one counter, with one wall below the start and one wall above. How far can a walk get?

To pass a wall, the walk must take a stair with a dead end at one of its ends. Two things can happen. If the dead end is on the far side, the walk steps into it and must
come back the same way. If the dead end is on the near side, the walk would have to be standing in it. But then it had come in by the
only edge there is, which is that very stair, unless it started there.

That is the whole argument. It uses nothing about disks, so we state it for any graph. The dots of a graph are called _vertices_ there, and a dead end,
a vertex with only one neighbor, is called a _leaf_. In the statement, $`S` is the set between the walls. The walk can leave $`S` only into a dead end, one step deep. The condition on the
neighbors of the start $`s` makes sure that the walk does not begin with such a stair.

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

For us, $`S` is the set of labels between two walls of one counter. Remember that the bad stairs of a wall are those going *up* from
it. So if $`lo` is the wall below and $`hi` the wall above, the floors between them are $`lo+1,\ldots,hi`.
Together they form a _slab_. One step changes one counter by one. So the only ways out of the slab are a stair between $`lo` and $`lo+1` and a stair between $`hi` and
$`hi+1`. Both stand at a wall.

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

So a walk that starts well between the two walls can reach the floor $`lo` below and the floor $`hi+1` above, one floor out on each side, and nothing beyond.

# The box

%%%
tag := "confinement"
number := false
-- Film place: chapter 5, second film "The box", steps 3 and 4.
%%%

Do this for all five counters. The walk starts at $`0` or at $`e_0`, so every counter starts on floor $`0` or $`1`, and after the first step it is on a floor from $`-1` to
$`1`. We take the lower wall at floor $`-3` or below and the upper wall at floor $`3` or above. Then the first step cannot cross either.

How far away are these walls? Here Chapter 4 gives what we need. By {bpref "all_walls"}[] there is a number $`K`, depending only on the radius, such that
every stretch of $`2K+1` floors contains a wall, for every counter and every point. So each counter is caught between two walls, and there is a bound on their
distance that does not depend on the point.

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

Here is the box for a smaller example, the point $`z=0` at $`r=1.95`. From $`0` one can reach $`18` labels.

:::figure TDCSGFigures.Confinement.componentOfZero (label := "component-of-zero") (links := TDCSGFigures.Confinement.componentOfZero_spec) (alt := "Labels inside a circular window appear layer by layer, by their distance from the label 0: first 0, then the three labels joined to it, and so on, each new layer tinted with the edges that reach it, until eighteen labels joined by edges into a star-shaped pattern fill the window: dots for weight zero, squares for weight one; the labels 0 and e0 lie on the horizontal axis through the window center.")
All labels that can be reached from $`0` for $`x=1/2` and $`r=1.95`: 18 labels, each
drawn at its place $`P(n)` inside the window $`|w-x|\le r/2`, dots for weight zero (the left
centers) and squares for weight one (the right centers), drawn layer by layer by their distance
from $`0` in the graph: 1, 3, 4, 4, 4 and 2 labels at distances 0 to 5, each layer tinted as it
appears. The labels $`0` and $`e_0` of the two initial centers have the places $`0` and $`1`;
each edge joins a weight-zero label $`n` to some $`n+e_j`. Every label has all counters in $`\{-1,0,1\}`. For each
counter the walls $`lo\le-3` and $`hi\ge3` nearest $`0` are $`(lo,hi)=(-4,4)` for
$`n_0`, $`(-3,10)` for $`n_1`, $`(-7,6)` for $`n_2` and $`n_3`, and $`(-3,10)` for $`n_4`, so
each label lies strictly between them, $`lo<n_j\le hi`.
:::

:::figure TDCSGFigures.coordinateBox (label := "coordinate-box") (inline := true) (links := TDCSGFigures.coordinateBox_spec) (alt := "Five horizontal rows, one per coordinate, with open rings for good levels and dots for the coordinate values reached by the component of zero.")
The labels of {figref "component-of-zero"}[] taken apart into their five counters, one row for each. In each row the rings mark the two walls,
and every dot is at $`-1`, $`0` or $`1`. In
general a walk may step one floor beyond the slab and return; the bound $`D` includes that extra
floor.
:::

A label is one choice in every row. If every counter lies between $`-D` and $`D`, there are at most $`(2D+1)^5` labels.

# From the box to the group

%%%
tag := "boxed-in-finite"
number := false
%%%

By {bpref "words_walks"}[], a place of the point is known once we know a label, one of five directions and one of two disks. The labels lie in the
box. So every point has at most $`10(2D+1)^5` places in the disks, and the bound is the same for all points. A point outside both disks has one place, its own.

It remains to pass from places to the group. The group consists of rearrangements of the whole plane, and a rearrangement is
more than what it does to one point. But the group is generated by two moves. If every point has at most $`N` places, there are only finitely many patterns in which the two
moves can permute the places of one point. What a word does to a point depends only on the pattern. So there are only finitely many
different rearrangements. This is the orbit-bound lemma {bpref "two_disk_finite"}[], and we need it in the following form: one finite list $`T` describes the places of every point.

:::lemma_ "box_finite" (lean := "TDCSG.finite_of_orbit_subset_insert_image") (uses := "group_orbit, two_disk_finite")
Let $`T` be a finite set, and for each point $`z` let $`f_z` be a map from $`T` to the plane. If
the orbit of every point $`z` lies in $`\{z\}\cup f_z(T)`, then $`GG_5(r)` is finite. The Lean
lemma holds for the two-disk group of any orders and radii.
:::

:::proof "box_finite"
Every orbit then has at most $`|T|+1` points, and by {bpref "two_disk_finite"}[] uniformly bounded orbits make the group
finite.
:::

In our case the finite list consists of all choices of a disk, a direction and a label from the box.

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

:::figure TDCSGFigures.radiusLineFinite (label := "radius-line-finite") (inline := true) (links := TDCSGFigures.radiusLineFinite_spec) (alt := "A line of radii with the critical radius R marked between 2 and 3. Above, the finite half ends in an open ring at R and is drawn thick; below, the infinite half starts with a filled dot at R.")
The radii $`r` with the critical radius $`R=\sqrt{3+\varphi}\approx2.149` marked. The group
$`GG_5(r)` is finite for $`r<R`, the upper half-line, drawn thick, which ends in an open ring because $`R` is not
one of its radii. It is infinite for $`r\ge R`, the lower half-line, which starts with a filled dot at
$`R`.
:::

# The critical radius

%%%
tag := "main-theorem"
number := false
%%%

{ref "chord"}[Chapter 2] showed that $`GG_5(r)` is
infinite for every $`r\ge R`. We have now seen that it is finite for every $`r<R`. Together the two halves
decide every radius. This is the {bpref "critical_radius_five"}[main theorem] stated in
Chapter 1: $`GG_5(r)` is finite if and only if $`r<R`, and the critical radius of order five is
exactly $`R=\sqrt{3+\varphi}`.

:::proof "critical_radius_five" (uses := "subcritical, threshold_infinite, critical_radius_of_iff")
Let $`r` be real. If $`r<R`, the group $`GG_5(r)` is finite by the
{bpref "subcritical"}[finite half]. If $`r\ge R`, it is infinite by the
{bpref "threshold_infinite"}[infinite half], so it is not finite. This is the equivalence. The
radii with an infinite group are then exactly the closed half-line $`[R,\infty)`, whose infimum
is $`R`, so the critical radius is $`R`.
:::

:::figure TDCSGFigures.radiusThreshold (label := "threshold-classification") (inline := true) (links := TDCSGFigures.radiusThreshold_spec) (alt := "Two half-lines meet at R. The finite half ends at an open ring and the infinite half begins at a filled dot.")
The two half-lines meet at $`R`. Below the open ring, one box bounds the orbits of all points.
At the filled dot, three words already give the point $`0` an infinite orbit. These
two arguments account for every radius, $`R` included.
:::

The equivalence is the Lean theorem `TDCSG.CriticalRadius.finite_GG_five_iff`, and the value of
the critical radius is `TDCSG.CriticalRadius.criticalRadius_five`; both appear in the Lean panel
of the main theorem. The library records three further consequences.

:::corollary "five_corollaries" (lean := "TDCSG.CriticalRadius.sSup_setOf_finite_GG_five, TDCSG.CriticalRadius.infinite_GG_five, TDCSG.CriticalRadius.infinite_orbit_zero_five") (uses := "critical_radius_five, threshold_infinite")
The supremum of the radii $`r` at which $`GG_5(r)` is finite is $`R`. For every $`r\ge R`,
the critical radius included, the group $`GG_5(r)` is infinite and the orbit of zero is infinite.
:::

:::proof "five_corollaries"
By the main theorem the radii with a finite group form the open half-line $`(-\infty,R)`, whose
supremum is $`R`. The other two statements are the infinite half.
:::

So nothing is left open at the critical radius itself. Below $`R` the orbits of all points are bounded by one
number, which depends only on $`r`. At $`R` a single orbit, that of $`0`, is already infinite.

*What was known.* The number $`\sqrt{3+\varphi}`, and an argument that the group is infinite there, appeared first in the thread
[Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
of the Twisty Puzzles forum. Both are excerpted in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf) of 2019. The
[2023 paper](https://arxiv.org/abs/2302.12950) by Hearn, Kretschmer, Rokicki, Streeter and Vergo introduced the two-disk groups and proves that the group is infinite at this radius, so
that the critical radius is at most $`\sqrt{3+\varphi}`.

The finite half says that the critical radius is not smaller. In June 2022 the forum member will\_57 wrote that, as far as they knew, finiteness below the radius could not be
proved even for fifths
([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)
of the thread). It is proved here, and we know of no earlier proof.

# Side remarks

%%%
tag := "boxed-in-remarks"
number := false
-- Still place: chapter 5, "Labels and places" (still), beside the first remark.
%%%

*Counting places.* The $`131` labels of the long walk give $`511` places of the point $`z=-0.6`. Each label accounts for five places, and
each edge glues two of them together: $`5\cdot131-144=511`. That no other two descriptions agree is a count in rounded numbers. _(Numerical.)_ For the six labels of
{ref "lift"}[Chapter 3] the same rule gives $`5\cdot6-5=25`, and there the count is decided exactly (`TDCSGFigures.Examples.short_orbit`).

*How far the walls are.* For the long walk, the nearest walls that the proof can use, at floor $`-3` or below and at floor $`3` or above, are
$`-87` and $`57` for $`n_0`, $`-16` and $`128` for $`n_1` and for $`n_4`, and $`-5` and $`139` for $`n_2` and for $`n_3`. Lean has proved that these floors are walls
(`TDCSGExamples.long_isGoodLevel_walls`); that they are the nearest is decided exactly (`TDCSGFigures.Examples.long_walls`). The counter $`n_0` has one more wall close by, at floor $`2`, just above the floors it uses: the nearest line of its comb misses
the middle strip by about $`0.00016`. _(Numerical.)_

*Walks that never use a stair at a wall.* This is common. For $`r\le4-\sqrt{15-7\varphi}\approx2.083` no stair fits at a wall at all, by a
{ref "walls-remarks"}[side remark of Chapter 4]. _(Proved on paper.)_ This covers {figref "component-of-zero"}[], with $`r=1.95`, and also the point with $`x=0.87` at $`r=1.8`, where
only $`0` and $`e_0` can be reached _(numerical)_. Closer to the critical radius there are stairs at walls, but a walk need not meet one. At $`r=2.12`, $`x=0.472`, one can reach
$`440` labels from $`0`, and none of the edges between them is a stair at a wall. _(Numerical.)_

*Reading the picture of 18 labels.* The window test and the search that make {figref "component-of-zero"}[] are simple. Start at zero and list the labels of all neighbors in the window, until each has been
visited. Segments that cross in the drawing do not meet in the graph: their crossing point is not a label, and each edge joins only its two ends, a
weight-zero label $`n` and a label $`n+e_j`.

*What is exact in the pictures.* The pictures of {figref "walk-to-leaf"}[] at which the circle rests are stated by `TDCSGFigures.Confinement.walkToLeaf_spec`. For
{figref "component-of-zero"}[] the finished picture is stated by `TDCSGFigures.Confinement.componentOfZero_spec`, and the layers by
`TDCSGFigures.Confinement.componentOfZero_keys`. The movement in between is illustration.

*An explicit bound.* The
Lean proof obtains the bound below $`R` from density and compactness, without an explicit value.
The written proof of the finite half, the note
{repoFile "notes/proofs/sharp-lower-bound-n5-pentagrid.md"}[Integer coordinate barriers for the fivefold disk rotations]
(`notes/proofs/sharp-lower-bound-n5-pentagrid.md` in the repository), makes the bound explicit.
Lemma 4 of that note, in its Section 3, “Integer cuts with only leaf edges”, says that every
$`M` consecutive levels contain a good level, which is the note's word for a wall (the note writes $`N` for $`M`). Its proof takes
for $`M` a Fibonacci number at most $`2L/\eta`, where $`L=\sqrt5/2` is the spacing of the stairs and $`\eta=(3+\varphi-r^2)/16`, and the last paragraph of Section 4, “Uniform
confinement and the group”, evaluates this as $`M\le16\sqrt5/\delta`, where
$`\delta=R^2-r^2`. This $`M` plays the role of $`2K+1` for the number $`K` of
{bpref "all_walls"}[]. By the paragraph “Orbits are uniformly bounded” of Section 4, every orbit then has at
most $`1+10(2M+7)^5` points. _(Proved on paper.)_ These explicit bounds are not part of the Lean development.
