/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigureTheorems
import TDCSG.CriticalRadius.Five

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Following the centers" =>

%%%
tag := "centers"
htmlSplit := .never
%%%

_The point jumps about in a tangle. Is there a calmer way to watch it?_

Chapter 1 followed the point $`z=0.86` at the radius $`r=2.13` through a list of turns that brought
it home. Here is the same list without the one letter that did nothing:
$$`b\,b\,a\,a\,a\,a\,a\,b\,b\,b.`
It has ten turns, and each of them moves the point. The trail of the point crosses itself and is hard
to read. In this chapter we watch the same ten turns in another way, and the tangle becomes a walk
between six dots.

The reward comes in the next two chapters. To show that a point has finitely many places, it will be
enough to show that such a walk meets finitely many dots.

# Hold the point, move the disks

%%%
tag := "centers-frames"
number := false
-- Film place: chapter 3, central film "Hold the point, move the disks" (steps 1 to 6), at r = 2.13, x = 0.93.
%%%

Draw the picture at half its size, with the left center at $`0` and the right center at $`1`. The two
centers are now at distance $`1`, each disk has radius $`r/2`, and the point $`z` sits at
$`x=(z+1)/2`. For our example $`r/2=1.065` and $`x=0.93`.

Now play the first letter, $`b`. The right disk turns clockwise by a fifth and carries the point with
it. Then take the whole picture and turn it back, counterclockwise by a fifth about the same center.
The point is again where it was. The right center has not moved either, because both turns were about
it. But the left center has moved: it has swung counterclockwise by a fifth about the right center.

Do this after every turn. The point then never moves at all. Instead the two centers move, one at a
time: the center of the disk that turns stays put, and the other center swings round it.

When may a disk turn the point? In the original picture the point must lie in the disk, that is,
within $`r` of its center. At half size, the center must lie within $`r/2` of the point. The point
does not move any more, so this is one fixed circle. Call the disk of radius $`r/2` about the point $`x`
the _window_. A center in the window can turn the point. A center outside it cannot.

These are the ten turns of the example, seen in this way.

* The first $`b` and the second $`b`: the right center stays, close to the point. The left center
  swings round it, to a second place and then to a third.
* Five times $`a`: now the left center stays, and the right center swings once all the way round it. Four
  of its five places lie outside the window, so all this time the right disk could not have
  turned the point. The fifth turn brings the right center back.
* Three times $`b`: the right center stays again. The left center goes on to a fourth place, to a
  fifth, and then home.

Keep a dot for every center that was in the window. There are six: one right center in the middle and five
left centers around it. That is the whole journey. Lean has checked that the ten
turns bring the point home (`TDCSGExamples.short_applyWord`). That every letter acts, the positions of the centers and the four
misses are decided exactly as well (`TDCSGFigures.Examples.short_frames`, `TDCSGFigures.Examples.short_stepAgrees`,
`TDCSGFigures.Examples.short_wait`).

:::figure TDCSGFigures.Lift.framePair (label := "change-of-frame") (alt := "Two panels on one clock. Left: two disks about 0 and 1, fixed, and a point that turns by fifths about the center of one of them. Right: a fixed window about x = 1/2 with a point at x, and a pair of centers with disks riding on them that turns by fifths about one of the centers. Before and during each turn a curved arrow about the turning center shows its direction in each panel, and between two turns the picture rests on the result of one letter with the arrows of the next; the turns alternate between the two centers. Two letters do not act; then a dashed ring marks a center and nothing moves.")
Another word, $`ab^{-1}aba^{-1}b^{-1}aba^{-1}b`, applied to $`z=0` at $`r=2.12`, seen in both ways on one
clock. Left, the usual view at half size: the disks about $`0` and $`1`
stay, and the point turns a fifth of a turn about the center of the disk of each letter
that acts, clockwise for $`a` and $`b` and counterclockwise for $`a^{-1}` and $`b^{-1}`. Right, the
point at $`x=1/2` and the window about it stay, and the pair of
centers, with the disks riding on them, turns a fifth of a turn the
other way about the active center. An arrow about the
active center in each panel shows each turn, its direction in that panel, before and while it
turns: between two turns the picture rests on the result of one letter with the arrows of the
next. The letters 3 and 8 do not act: a dashed ring marks the center of their disk while nothing
moves. On the right that center lies outside the window, exactly when on the left the point lies
outside the disk.
:::

# Five arrows

%%%
tag := "centers-arrows"
number := false
-- Film place: chapter 3, central film "Hold the point, move the disks" (step 7, the legend of arrows).
%%%

The two centers are always at distance $`1`. So the way from one to the other is an arrow of length $`1`,
and the arrow only ever turns by fifths. There are five such arrows.

To name them, read the points of the plane as complex numbers and put $`\zeta=\exp(2\pi i/5)`. This is the
point one fifth of the way round the circle of radius $`1`, counterclockwise from $`1`. Multiplying by $`\zeta`
turns the plane by a fifth. The five arrows are
$`\zeta^0=1`, $`\zeta`, $`\zeta^2`, $`\zeta^3` and $`\zeta^4`: the arrow $`\zeta^0` points to the
right, and each next one is turned by a fifth of a turn. After $`\zeta^4` comes $`\zeta^5=1` again.

We always read the arrow from the left center to the right center. A step from a left center goes
forward along an arrow. A step from a right center goes backward along one.

:::figure TDCSGFigures.Lift.unitSteps (label := "unit-steps") (inline := true) (links := TDCSGFigures.Lift.unitSteps_spec) (alt := "A circular window about x = 1/2 and five unit steps from the point 0. The steps to 1, zeta and zeta to the fourth end inside the window as filled markers; the steps to zeta squared and zeta cubed are dashed and end outside it as open rings.")
The five arrows from a left center at $`0`, with the window $`|w-x|\le r/2` (shaded) at $`x=1/2` (the
cross) and $`r=1.95`. The label $`e_j` at the end of the arrow $`\zeta^j` is explained in the next section. The
steps to $`1`, $`\zeta` and $`\zeta^4` end in the window (solid, ending in filled markers), so a
right center there can
act; those to $`\zeta^2` and $`\zeta^3` end outside it (dashed, ending in open rings). The
ends $`\zeta` and $`\zeta^4` lie only just inside, at distance about $`0.970` from $`x`
against $`r/2=0.975`.
:::

# Five counters

%%%
tag := "centers-counters"
number := false
-- Film place: chapter 3, central film "Hold the point, move the disks" (step 8, the counters).
%%%

Give each arrow a counter, and number the counters like the arrows: $`n_0`, $`n_1`, $`n_2`, $`n_3`,
$`n_4`. So the third counter is $`n_2`. Start with all five at $`0`, on the left center at $`0`. A forward
step along $`\zeta^j` raises $`n_j` by one. A backward step along $`\zeta^j` lowers $`n_j` by one. The
other four counters stay.

The five numbers tell us where we are, since the place is the sum of all the arrows walked. We call
them the _label_ of the center.

:::definition "center_projection" (lean := "TDCSG.Five.dir, TDCSG.Five.Label, TDCSG.Five.Label.basis, TDCSG.Five.Label.proj, TDCSG.Five.Label.weight")
A _label_ is a list of five whole numbers $`n=(n_0,\ldots,n_4)`. Its place in the
plane is
$`P(n)=\sum_j n_j\zeta^j`, and its _weight_ is the sum $`\sum_j n_j`. Both are additive in $`n`. Write
$`e_j` for the label with $`n_j=1` and all other counters $`0`.
:::

As a statement about sums, the counting rule reads as follows.

:::lemma_ "unit_step" (lean := "TDCSG.Five.Label.proj_basis, TDCSG.Five.Label.weight_basis") (uses := "center_projection")
The label $`e_j` has the place $`\zeta^j` and the weight one. So adding $`e_j` to a label moves its
place forward along the arrow $`\zeta^j` and raises its weight by one.
:::

:::proof "unit_step"
The sums defining $`P(e_j)` and the weight of $`e_j` have the single nonzero term $`\zeta^j`,
respectively $`1`. Additivity gives the second sentence.
:::

Forward and backward steps alternate, because the steps go from left centers to right centers and
back. The first left center has weight $`0`. So the five counters add up to $`0` at every left
center and to $`1` at every right center. The label alone tells the two kinds apart.

In the example the six centers have these labels, with their distances from the point $`x=0.93`.

* The left center where we start: $`0=(0,0,0,0,0)`, at distance $`0.93`.
* The right center in the middle: $`e_0=(1,0,0,0,0)`, at distance $`0.07`.
* The second place of the left center: $`e_0-e_1=(1,-1,0,0,0)`, at distance about $`0.981`.
* The third: $`e_0-e_2=(1,0,-1,0,0)`, at distance about $`1.057`, just inside the window's edge at $`1.065`.
* The fourth: $`e_0-e_3=(1,0,0,-1,0)`, also at about $`1.057`.
* The fifth: $`e_0-e_4=(1,0,0,0,-1)`, at about $`0.981`.

A swing of the left center, say from $`0` to $`e_0-e_1`, is not one step but two: from the old place forward to the
right center, and from there backward to the new place.

# The graph of centers

%%%
tag := "centers-graph"
number := false
%%%

Now forget the turns and keep only the dots and the steps. A _graph_ is a set of dots, some of them joined by
edges. Two dots joined by an edge are _neighbors_. A _walk_ goes from dot to dot along edges, and it may use an
edge in either direction and as often as it likes.

:::definition "active_graph" (lean := "TDCSG.Five.InWindow, TDCSG.Five.CenterEdge, TDCSG.Five.centerGraph, TDCSG.Five.CenterReach") (uses := "center_projection")
Fix the radius $`r` and the window's center $`x`. A label $`n` lies in the window when
$`|P(n)-x|\le r/2`. The _center graph_ joins a label $`n` of weight zero to $`n+e_j`, for each $`j`, when both lie
in the window. A label is
_reachable_ when a walk joins it to $`0` or $`e_0`, the labels of the two centers we start with.
:::

Every edge joins a left center to a right center, and it stands for one step along one arrow. The
reachable labels are the only centers that any list of turns can use. In the example they are the six we have seen, and no others (proved in Lean for this example,
`TDCSGExamples.short_centerReach_iff`). Only $`e_0` among them is a right center. So it is joined to each of the five left centers, and none of these has another neighbor.

In {figref "unit-steps"}[], with $`x=1/2` and $`r=1.95`, three of the five possible neighbors of
$`0` are in the window. The center graph keeps precisely these three edges at $`0`. Which other edges
survive depends on where their own ends lie.

# One turn, seen twice

%%%
tag := "centers-turn"
number := false
%%%

This section gives the exact form of the picture with which the chapter began. If you trust that picture, go on to
{ref "lift"}[Words become walks]; nothing there depends on the details here.

The next lemma says that the two views always agree. The second view is called the _moving frame_. We need a name for its state: the label
$`n` of the current left center, and the number $`j` of the arrow from it to the current right center,
whose label is then $`n+e_j`. The motion $`T_{n,j}(w)=P(n)+\zeta^jw` carries the first view, at half size, onto the second. It sends the
left center $`0` to $`P(n)` and the right center $`1` to $`P(n+e_j)`. And it must send the current point, at half size $`(y+1)/2`, to
the held point $`x`. That is the equation in the lemma. The number $`j` is counted round the
circle: after $`4` comes $`0`.

The reason is the one we have seen. Turning the point one way about a center, or turning everything else the other
way about the same center, gives the same picture up to a motion of the whole plane.

:::lemma_ "frame_pair" (lean := "TDCSG.Five.framePicture_genA_genB, TDCSG.Five.halved_genA, TDCSG.Five.halved_genB, TDCSG.Five.frameMap_succ_zeta_pow_four_mul, TDCSG.Five.frameMap_add_basis_sub_basis_succ, TDCSG.Five.proj_add_basis_succ_sub, TDCSG.Five.proj_add_basis_sub_basis_succ_sub, TDCSG.Five.framePicture_symm, TDCSG.Five.halved_permA_symm, TDCSG.Five.halved_permB_symm") (uses := "disk_rotation, center_projection, unit_step")
Let $`y` be framed by $`(n,j)`, that is $`2(x-P(n))=\zeta^j(y+1)`, and let $`T_{n,j}(w)=P(n)+\zeta^jw`.
Then $`T_{n,j}` sends $`0`, $`1` and $`(y+1)/2` to $`P(n)`, $`P(n+e_j)` and $`x`. If $`a` acts at
$`y`, the halved point turns about $`0` by $`\zeta^4`, a fifth of a turn clockwise, and
$`T_{n,j+1}` sends the new picture onto $`P(n)`, $`P(n+e_{j+1})` and $`x` again: in the moving
frame the left center stays and the right center turns about it by a fifth of a turn
counterclockwise. If $`b` acts, the same holds about $`1` and the right center, with the frame
$`(n+e_j-e_{j+1},j+1)`. The inverses turn the other way: if $`a^{-1}` acts, the halved point
turns about $`0` by $`\zeta`, a fifth of a turn counterclockwise, the frame becomes $`(n,j-1)`,
and in the moving frame the right center turns about the left one by a fifth of a turn
clockwise; if $`b^{-1}` acts, the same holds about $`1` and the right center, with the frame
$`(n+e_j-e_{j-1},j-1)`. A letter that does not act fixes $`y` and the frame.
:::

:::proof "frame_pair"
The images of $`0` and $`1` are $`P(n)` and $`P(n)+\zeta^j=P(n+e_j)`, and $`T_{n,j}((y+1)/2)=x` is
the framing equation divided by two.

If $`a` acts, the halved point $`w` becomes $`\zeta^4w`, and
$`T_{n,j+1}(\zeta^4w)=P(n)+\zeta^{j+1}\zeta^4w=T_{n,j}(w)`, since $`\zeta^5=1`. If $`b` acts, $`w` becomes
$`1+\zeta^4(w-1)`. Put $`n'=n+e_j-e_{j+1}`. Then
$`T_{n',j+1}(1+\zeta^4(w-1))=P(n')+\zeta^{j+1}+\zeta^j(w-1)=P(n)+\zeta^jw=T_{n,j}(w)`. For the
inverses, a turn of the halved point by $`\zeta` about $`0` composed with $`T_{n,j-1}`
is $`T_{n,j}`, since $`\zeta^{j-1}\zeta=\zeta^j`, and about $`1` the same holds with the label $`n+e_j-e_{j-1}`.

So the updated motion sends the turned picture to the same three points,
with the turned center in place of the old one. The arrow from the left center to the right one changes from
$`\zeta^j` to $`\zeta^{j+1}` or to $`\zeta^{j-1}`, which is a fifth of a turn counterclockwise or clockwise. A letter that does
not act changes neither the point nor, by definition, the frame.
:::

# Words become walks

%%%
tag := "lift"
number := false
%%%

Now put all the turns together. Whatever word we play, the centers that act form a walk in the center graph, and
from the last center we can read off the place of the point. Only two more things are needed: which disk the center belongs to, and the arrow at that moment.

A turn keeps the center that acts and swings the other one round it. The old place of the
other center, the center that acts, and the new place are joined by unit steps. So from a reachable center in the window we only ever get to
reachable centers in the window, or to a center outside it, which cannot act. The formula in the theorem undoes the change of view: it turns the picture back to where the
disks were at the start.

:::theorem "words_walks" (lean := "TDCSG.Five.Framed, TDCSG.Five.framed_of_mem_orbit, TDCSG.Five.exists_centerReach_of_mem_orbit") (uses := "group_orbit, generated_by_two, active_graph, unit_step")
Let $`x=(z+1)/2`. Every point $`y` of the orbit of $`z` that lies in one of the two closed disks
has the form $`y=c+2(x-P(n))/\zeta^j` for a center $`c\in\{-1,1\}`, a direction $`j` and a
label $`n` that is reachable in the center graph.
:::

:::proof "words_walks"
Carry an invariant along the orbit. The current point $`y` is framed by a weight-zero label
$`n` and a direction $`j` with $`2(x-P(n))=\zeta^j(y+1)`, so that $`2(x-P(n+e_j))=\zeta^j(y-1)`.
Thus $`n` and $`n+e_j` label the current left and right centers. The invariant also says that each of them that lies in
the window is reachable. The point $`z` is framed by $`n=0` and $`j=0`, with the centers $`0` and $`e_0`.

Taking absolute values in the two equations, $`y` lies in the left disk exactly when $`n` lies in the window, and in
the right disk exactly when $`n+e_j` does.

If $`a` acts at $`y`, then $`y` lies in the left disk, so $`n` lies in the window and is reachable. The left
label stays, $`j` increases by one, and the new right label $`n+e_{j+1}` is joined to $`n` by an
edge whenever it lies in the window. If $`b` acts, the right label $`n+e_j` lies in the window, is reachable and stays, and the
new left label $`n+e_j-e_{j+1}` is joined to it in the same way. The two equations hold for the new point, since
the generators turn by $`\zeta^{-1}` and $`\zeta^{j+1}\zeta^{-1}=\zeta^j`. A generator that does not act
changes nothing. Each generator has order five, so its inverse is a power of it, and since the
group is generated by $`a` and $`b` the invariant holds on the whole orbit.

Let now $`y` lie in one of the disks. The center of that disk has a label in the window, which is therefore
reachable. Solving its equation for $`y` gives the formula, with $`c=-1` and the label $`n` for the left disk, and with $`c=1` and
the label $`n+e_j` for the right disk.
:::

A point outside both disks is never moved, so the theorem covers every place a point can get to, apart from that case.

Count with it. In the example there are six labels, and five directions for each. That gives $`30` descriptions of
places. All thirty occur. A walk can be played as turns, and turning the disk of its last center up to four more times
gives the five directions. Each of the five edges describes one place twice: at that moment both centers are in the window, and either one may be called the
active one. So there are at most $`30-5=25` places. No two other descriptions agree: the thirty give exactly $`25` different
points, a count decided exactly in Lean (`TDCSGFigures.Examples.short_orbit`).

_Finitely many reachable labels give finitely many places._ This is what the change of view was for.

# Near is not enough

%%%
tag := "centers-near"
number := false
-- Film place: chapter 3, closing film "Near is not enough".
%%%

The walk never leaves the window, and the window is small. Does that not already leave only finitely many labels?

It does not. Take the label $`(0,1,-1,-1,1)`. Leaving the window aside, it is four steps from the start, and its place is
$`\sqrt5\approx2.236`. Now look at these labels, each with its place on the horizontal line.

* $`(0,1,-1,-1,1)` at $`2.236`
* $`(2,-1,0,0,-1)` at $`1.382`
* $`(-2,2,-1,-1,2)` at $`0.854`
* $`(4,-3,1,1,-3)` at $`0.528`
* $`(-6,5,-2,-2,5)` at $`0.326`
* $`(10,-8,3,3,-8)` at $`0.202`

The counters grow, and the places come closer to $`0`. Each place is $`0.618` times as far away as the one before (decided exactly in Lean for these
six, `TDCSGFigures.Examples.near_labels`).

This goes on for ever. _(Proved on paper, here.)_ Continue the list by the rule that each label is the one two places before it minus the one just before it:
$`n_{k+2}=n_k-n_{k+1}`, counter by counter. Let $`\varphi=(1+\sqrt5)/2` be the golden ratio, so that $`1/\varphi\approx0.618` and
$`1/\varphi^2=1-1/\varphi`. The first two places are $`\sqrt5` and $`\sqrt5/\varphi`. Places add up like labels, so the place of the label number $`k`, counted from
$`0`, is always $`\sqrt5/\varphi^k`, because these numbers follow the same rule. All these labels have weight $`0`. Their places are all different, so the labels are too. And
there are only finitely many labels with all counters below a given size. So the counters grow beyond every bound, while the places shrink towards $`0`.

A small circle has room for labels with counters as large as you like. It is not enough that the walk stays near. If
the counters are to stay small, something other than lack of room must stop them. What that is, below the critical radius, is the question of {ref "walls"}[Chapter 4].

# Side remarks

%%%
tag := "centers-remarks"
number := false
%%%

*One place, one label.* Two different centers in the graph never share a place. _(Proved on paper, here and in Section 1 of the note
{repoFile "notes/proofs/sharp-lower-bound-n5-pentagrid.md"}[Integer coordinate barriers for the fivefold disk rotations].)_ Suppose two labels have the
same place, and let $`d` be their difference, so that $`\sum_jd_j\zeta^j=0`. The polynomial
$`1+t+t^2+t^3+t^4` is irreducible over the rational numbers and has the root $`\zeta`. So it divides $`\sum_jd_jt^j`, and the five numbers $`d_j` are all equal. Then
the weights differ by a multiple of $`5`. But the weights in the graph are $`0` or $`1`, so all $`d_j` are $`0`. The proof of the main
theorem does not use this.

*The words of Lean.* The library calls the pair $`(n,j)` a frame. The center graph is
`TDCSG.Five.centerGraph`, the window test is `TDCSG.Five.InWindow`, and a reachable label is
`TDCSG.Five.CenterReach`. The invariant of the proof of {bpref "words_walks"}[] is `TDCSG.Five.Framed`.

*Two kinds of facts about the examples.* A name that begins with `TDCSGExamples` is a theorem about the center graph
and the turns that the proof itself uses. A name that begins with `TDCSGFigures.Examples` is an exact computation with the
definitions from which the figures are drawn.

*What is exact in the picture of the two views.* The key frames of {figref "change-of-frame"}[] are exact: each is drawn from the states of the word
computed in $`\mathbb Z[\zeta]`, and each turn of a fifth carries one key frame onto the next,
as {bpref "frame_pair"}[] says. Between two key frames the drawn items turn about the
stated center.

*Why that word.* The word of {figref "change-of-frame"}[] was chosen so that the turns alternate between the two centers. They do at every step
except across the letters 3 and 8, where the same center turns twice; this cannot be avoided. A
letter that acts leaves the point in its own disk, since a rotation maps its disk onto itself, so
the same letter or its inverse, a power of it, would act again. So a letter that does not act is
of the other kind than the last letter that acted, and the next letter that acts turns about the
same center as that one. The radius $`r=2.12`, still below $`\sqrt{3+\varphi}\approx2.149`,
makes every decision of this word, to act or not, visible in the picture: each center tested lies
at least $`0.08` inside or outside the window, at half size, where the window
has radius $`r/2`. At $`r=1.95` the second letter of any word whose first two letters turn about
different centers is decided by less than $`0.005` in the same units.
