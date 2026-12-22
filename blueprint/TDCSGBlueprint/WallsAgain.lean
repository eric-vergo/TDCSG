/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.Statements

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Walls again" =>

%%%
tag := "walls-again"
htmlSplit := .never
-- Film place: chapter 7, central film "One wall per direction" (notes/storyboards.md), steps 1 to 8.
-- Steps 1 and 2 belong to the section watch-the-height, step 3 to two-counters-and-a-wall, steps 4 and 5 to
-- a-corner-beyond-the-wall and count-the-visit-as-no-climb, step 7 to a-second-direction, step 8 to
-- even-at-the-critical-radius. The numbers in the text are those of r = 1.71, start 0.854 i, T = 0.853.
-- At r = 1.70 no stair leaves the strip, so the correction would not be needed.
%%%

_Do walls also explain where eighths, tenths and twelfths stop being finite?_

In Chapter 6 some point has infinitely many places as soon as the radius reaches $`\sqrt{10-5\sqrt2}`
for eighths, $`\sqrt{4-\varphi}` for tenths and $`\sqrt{40-22\sqrt3}` for twelfths. This chapter shows
that below these radii every point has finitely many places. The tool is the wall of Chapter 4:
a floor that a walk cannot pass. It works almost unchanged. In one tiny corner of the picture the
reason given there fails, and we have to count more cleverly.

Eighths are the running example. The numbers for tenths and twelfths differ, the argument does not.

# One point at a time

%%%
tag := "one-point-at-a-time"
number := false
%%%

For fifths we found one bound for the number of places of all points, and that made the group finite.
Here we shall only show that each point has finitely many places, with no common bound. Is that
enough? A priori the numbers could grow without limit as the point moves. They do not, and the reason
is that a nearby point can visit only nearby places.

Take a point $`p` with finitely many places. Some of these places lie in the left disk, some outside,
and those outside are a little way off the rim, because there are only finitely many. Start at a point
$`q` very close to $`p` instead, and make the disks a tiny bit larger. Wherever $`q` goes, it stays
close to some place of $`p`, always at the same small distance. If a disk turns $`q`'s place, it also
turns the nearby place of $`p`. If a disk misses $`q`'s place, $`q` stays where it is, still beside that
place of $`p`. The short line from the place of $`p` to the place of $`q` is only ever turned by
$`n`ths of a full turn, so it has at most $`n` directions. So $`q` has at most $`n` times as many
places as $`p`.

:::lemma_ "nearby_orbits" (lean := "TDCSG.exists_pos_encard_orbit_le_of_finite, TDCSG.isClosed_setOf_infinite_orbit, TDCSG.exists_lt_finite_GG_of_forall_finite_orbit") (uses := "group_orbit, two_disk_support, two_disk_finite")
Let the orbit of $`p` under $`GG_n(r)` be finite. There are $`\delta>0` and $`N` such that for every
$`q` with $`|q-p|<\delta` and every $`s\le r+\delta` the orbit of $`q` under $`GG_n(s)` has at most
$`N` points. Hence, for fixed $`n` and $`r`, the points with an infinite orbit form a closed set. If
every orbit of $`GG_n(r)` is finite, then $`GG_n(s)` is finite for some $`s>r`.
:::

:::proof "nearby_orbits"
For $`n=0` the generators are the identity. Let $`n\ge1`, let $`O` be the orbit of $`p`, and let
$`\Omega` be the set of the $`n` complex numbers $`u` with $`u^n=1`. Only finitely many distances
$`|y-c|` with $`y\in O` and $`c=\pm1` exceed $`r`. Choose $`\delta>0` such that each of them exceeds
$`r+2\delta`. Let $`|q-p|<\delta` and $`s\le r+\delta`, and put
$`S=\{y+u(q-p):y\in O,\ u\in\Omega\}`. This set has at most $`N=n\,|O|` points and contains $`q`.

It is mapped into itself by the turn of the disk of radius $`s` about $`c`. Take $`w=y+u(q-p)` in
$`S`. If $`|w-c|>s`, the turn fixes $`w`. If $`|w-c|\le s`, then
$`|y-c|<s+\delta\le r+2\delta`, so $`|y-c|\le r` by the choice of $`\delta`. Then the turn of the disk
of radius $`r` moves $`y` to a point $`y'=c+\omega(y-c)` of $`O`, and the turn at radius $`s` moves
$`w` to $`c+\omega(w-c)=y'+\omega u(q-p)`, which is in $`S`. The inverse of a turn is a power of it.
So the orbit of $`q` stays in $`S`, which proves the first statement. With $`s=r` it says that the
points with a finite orbit form an open set.

Now let every orbit at radius $`r` be finite. A closed ball of radius $`|r|+2` about $`0` contains
both disks at every radius up to $`r+1`. It is compact, so finitely many of the neighborhoods just
found cover it. Let $`\delta\le1` be the smallest of their numbers $`\delta`, and $`N\ge1` the largest
of their bounds. At radius $`s=r+\delta` every point of the ball has at most $`N` places, and every
point outside the ball has one. By {bpref "two_disk_finite"}[] the group is finite.
:::

The lemma gives more than we asked for. It says that a group with finite orbits only is finite, and
that it stays finite when the disks grow a little. So the set of radii with a finite group has no last
element: at the critical radius itself the group is already infinite.

:::theorem "matching_order_attainment" (lean := "TDCSG.infinite_GG_iff_exists_infinite_orbit, TDCSG.infiniteRadii_eq_Ici, TDCSG.exists_infinite_orbit_on_boundary_criticalRadius") (uses := "critical_radius_def, group_orbit, two_disk_finite, nearby_orbits, infinite_of_orbit, radius_monotonicity")
For matching rotation orders and a common radius, the group is infinite exactly when some
orbit is infinite. If the group is infinite at some radius, then the set of radii with an
infinite group is the closed half-line beginning at the critical radius. At the critical
radius there is a point on a disk boundary with an infinite orbit.
:::

:::proof "matching_order_attainment"
*Infinite group, infinite orbit.* An infinite orbit forces an infinite group. Conversely, suppose that
every orbit at radius $`r` is finite. By {bpref "nearby_orbits"}[] the group is finite at some radius
$`s>r`, and by {bpref "radius_monotonicity"}[] it is finite at $`r`.

*The closed half-line.* By monotonicity, a radius above one with an infinite group has an infinite
group. So the radii with an infinite group form a half-line from the critical radius $`\rho` on, with
or without $`\rho`. If the group were finite at $`\rho`, all its orbits would be finite, and by the
lemma the group would be finite at some $`s>\rho`, which it is not. So $`\rho` belongs to the
half-line.

*The rim.* Let the group be infinite at radius $`r`, and let $`I` be the set of points with an
infinite orbit. It is not empty by the first part, it is closed by the lemma, and it is bounded, since
points outside both disks have one place. The group maps $`I` to itself. Suppose that $`I` has no point
on the two boundary circles. Then there is $`\eta>0` such that every point of $`I` is farther than
$`\eta` from both circles, because $`I` is compact. Let $`p\in I` and $`|w|<\eta`. For every $`g` in the
group there is $`u` with $`u^n=1` and $`g(p+w)=g(p)+uw`. This is so for the identity, and if it is so
for $`g`, then $`g(p)` and $`g(p)+uw` lie in the same disks, since $`g(p)\in I`, so that the next turn
moves both by the same rotation or fixes both. The points $`g(p)` take infinitely many values and $`u`
takes finitely many. So $`p+w` has an infinite orbit. Hence $`I` contains the disk of radius $`\eta`
about each of its points. A nonempty set with this property is the whole plane, but $`I` is bounded.

So at every radius with an infinite group there is a point of a boundary circle with an infinite orbit. _(Proved on paper.)_
In Lean this last part is proved at the critical radius, by another argument. Take a point whose orbit
is infinite at the critical radius. In smaller disks its orbit is finite, so at the critical radius the
orbit must meet the rim or come arbitrarily close to it. In the first case the place on the rim has
the same infinite orbit. In the second case the places accumulate at a point of the rim. All of them have
infinite orbits, and the points with an infinite orbit form a closed set, so this point of the rim has an
infinite orbit too.
:::

From now on we follow one point.

# Watch only the height

%%%
tag := "watch-the-height"
number := false
%%%

In Chapter 3 the point stood still and the disk centers walked around it. Now hold the center in use
still instead, and let the point walk. The picture is the same up to a shift. As there, it is drawn at
half scale and turned back after each move, so that the moves themselves become invisible. What
remains is the change from one center to the other: the point makes a step of length $`1`, in one of
the directions of an $`n`th of a turn. And it stays within distance $`r/2` of the center, since it must
be in the disk in use.

So the _window_ is now a disk of radius $`r/2` about $`0`, and the walker takes steps of length $`1`
inside it.

:::definition "normalized_walk" (lean := "TDCSG.CriticalRadius.NormalizedStep, TDCSG.CriticalRadius.normalizedWalk")
Let $`R` be a real number and $`n` an order. A _step_ joins two points $`v` and $`v'` with
$`|v|\le R`, $`|v'|\le R` and $`v'=v+u` or $`v'=v-u`, where $`u^n=1`. The _walk set_ of a point is the
set of all points that can be reached from it by finitely many steps.
:::

:::lemma_ "walk_to_orbit" (lean := "TDCSG.CriticalRadius.finite_GG_of_finite_normalizedWalk") (uses := "normalized_walk, disk_rotation, generated_by_two, two_disk_support, matching_order_attainment")
Let $`n\ge1`. If the walk set of every $`v` with $`|v|\le r/2` is finite, where steps are taken in the
disk of radius $`R=r/2`, then $`GG_n(r)` is finite.
:::

:::proof "walk_to_orbit"
By {bpref "matching_order_attainment"}[] it is enough that every orbit is finite. A point outside both
disks has one place. Let $`z` lie in the disk about $`c_0=\pm1` and put $`v_0=(z-c_0)/2`, so that
$`|v_0|\le r/2`.

*Claim.* Every place of $`z` has the form $`y=c+2uv` with $`c=\pm1`, $`u^n=1` and $`v` in the walk set
of $`v_0`. This holds for $`z`, with $`c=c_0`, $`u=1` and $`v=v_0`. Let it hold for $`y`, and turn the
disk about $`d=\pm1`, by the factor $`\omega`. If $`y` is not in that disk, nothing changes. If
$`d=c`, the new place is $`c+2(\omega u)v`: the same $`v`, another $`u`. If $`d=-c`, write
$`y=d+2uv'` with $`v'=v+c\,u^{-1}`, which is possible because $`c-d=2c`. As $`y` is in the disk about
$`d`, we have $`|v'|\le r/2`. So $`v'` is one step from $`v`, and it is in the walk set. The new place
is $`d+2(\omega u)v'`. The inverse of a turn is a power of it. This proves the claim.

There are two values of $`c`, $`n` values of $`u` and finitely many of $`v`. So the orbit is finite.
:::

Now forget how far left or right the walker is, and watch only its _height_, the imaginary part of
$`v`. For eighths a step has one of eight directions. Two of them are level. Four are slanted and
change the height by $`\frac{\sqrt2}2\approx0.707`, up or down. Two are vertical and change it by
$`1`.

Every order in this chapter has two basic step heights, $`A` and $`B`, whose ratio is irrational. Each
step is level, or it climbs or descends by $`A`, or by a whole multiple of $`B`. The table lists the
steps by size, height first, then the sideways part.

:::table +header
*
  * Order
  * Steps, as (height, sideways)
  * $`A`
  * $`B`
  * $`A/B`
*
  * 8
  * $`(0,1)`, $`(A,A)`, $`(1,0)`
  * $`\frac{\sqrt2}2\approx0.707`
  * $`1`
  * $`\frac{\sqrt2}2`
*
  * 10
  * $`(0,1)`, $`\left(A,\frac{\varphi-1}2\right)`, $`\left(B,\frac\varphi2\right)`
  * $`\sin72^\circ\approx0.951`
  * $`\sin36^\circ\approx0.588`
  * $`\varphi`
*
  * 12
  * $`(0,1)`, $`\left(A,\frac12\right)`, $`\left(B,\frac{\sqrt3}2\right)`, $`(1,0)`
  * $`\frac{\sqrt3}2\approx0.866`
  * $`\frac12`
  * $`\sqrt3`
:::

For order 12 the vertical step has height $`1=2B`, so it counts twice.

# Two counters and a wall

%%%
tag := "two-counters-and-a-wall"
number := false
%%%

Two kinds of climbing, two counters. Let $`h` count the steps of height $`A`, up minus down, and let
$`k` count the climbs by $`B` in the same way. If the walker starts at height $`y_0`, its height is
$`y_0+hA+kB`. The value of $`h` is the _floor_, as in Chapter 4, and a step of height $`A` is a
*stair* between two floors.

Where can a stair stand? The stair from floor $`m` to floor $`m+1` has its midpoint at height
$`y_0+\left(m+\frac12\right)A+kB` for a whole number $`k`. So on each floor the midpoints lie on evenly
spaced horizontal lines, a distance $`B` apart: the comb of Chapter 4, lying on its side. One floor up,
the comb has moved by $`A`, an irrational part of its spacing.

Suppose that all stairs had their midpoints in the _strip_ of heights between $`-\left(\frac B2-\eta\right)`
and $`\frac B2-\eta`, for some $`\eta>0`. The strip is a little narrower than the spacing. So on some
floors no line falls into it. Such a floor has no stair up, and this is a wall. As in Chapter 4, the
irrational shift brings walls again and again, above and below. The walker is caught between two of
them, $`h` takes finitely many values, and then so does $`k`, because the window has bounded height.

The next statement says this with one addition, which we need in a moment. Some points of the window
may carry a _mark_, $`+1` or $`-1`, and we do not count $`h` but $`h` minus the mark. All other points
have mark $`0`.

:::theorem "projected_walls" (lean := "TDCSG.CriticalRadius.finite_im_image_normalizedWalk") (uses := "normalized_walk, irrational_levels")
Let $`A`, $`B>0` and $`\eta>0` be real numbers with $`A/B` irrational. Give each point $`v` with
$`|v|\le R` a mark $`\sigma(v)\in\{-1,0,1\}`. Suppose that every step from $`v` to $`v'` is of one of
two kinds:

1. its change of height is $`A\,(\sigma(v')-\sigma(v))+Bk` for some integer $`k`;
2. neither end is marked, its change of height is $`A` or $`-A`, and its midpoint has height strictly
   between $`-(B/2-\eta)` and $`B/2-\eta`.

Then the points of the walk set of each $`p` with $`|p|\le R` have finitely many heights.
:::

:::proof "projected_walls"
Write $`y(v)` for the height of $`v`, and let $`b=y(p)-A\,\sigma(p)`.

*Two walls.* Apply {bpref "irrational_levels"}[] with spacing $`B`, shift $`A` and offset
$`b+\frac A2`. It gives integers $`m_-<0` and $`m_+\ge0` such that for $`m=m_-` and for $`m=m_+` every
integer $`k` satisfies
$`\left|b+\left(m+\frac12\right)A+Bk\right|>\frac B2-\eta`.

*The corrected counter.* Every point $`v` of the walk set satisfies
$`y(v)-A\,\sigma(v)=b+qA+kB` for some integers $`q` and $`k` with $`m_-<q\le m_+`. For $`p` take
$`q=k=0`. Let it hold for $`v`, and let $`v'` be one step away. If the step is of the first kind, then
$`y(v')-A\,\sigma(v')` differs from $`y(v)-A\,\sigma(v)` by a multiple of $`B`, and the same $`q`
serves. If it is of the second kind and goes up, both marks are $`0`, and the midpoint has height
$`b+\left(q+\frac12\right)A+kB`. This lies in the strip, so $`q\ne m_+`. Then $`q+1\le m_+`, and
$`q+1` serves for $`v'`. If it goes down, the midpoint has height
$`b+\left(q-\frac12\right)A+kB`, so $`q-1\ne m_-`, and $`q-1` serves.

*Finitely many heights.* There are finitely many values of $`q` and of $`\sigma`. For each of them
$`|y(v)|\le R` leaves finitely many $`k`. So there are finitely many heights.
:::

# A corner beyond the wall

%%%
tag := "a-corner-beyond-the-wall"
number := false
%%%

Do all stairs have their midpoints in the strip? Look at the highest stair that fits. It hangs from
the top of the window, at height $`R=r/2`, so its midpoint has height at most $`R-\frac A2`. This is
less than $`\frac B2` as long as $`R` is less than
$$`H=\frac{A+B}2.`
So for $`r<A+B` all stairs stand in the strip for a suitable $`\eta`, there is nothing to correct, and
the proof is almost done. For eighths $`A+B\approx1.7071`, very close to the critical radius
$`1.7114`. For tenths the two numbers are $`1.5388` and $`1.5434`, for twelfths $`1.3660` and
$`1.3765`.

The last little bit is the hard part. When $`r` is between these two numbers, the window reaches
higher than $`H`. A small _cap_ appears at the top, and a stair that starts in the cap can have its
midpoint outside the strip.

For fifths this did not hurt. There, a stair outside the strip ended in a dead end. Here it need not.
Take $`r=1.71` and start at $`v=0.854i`, just below the top of the window at $`0.855`. Three steps stay in
the window. Two are stairs down, one to the left and one to the right, which end at height $`0.147`, at
distance $`0.722` from the center. The third goes straight down by $`1`, to height $`-0.146`. The
midpoints of the two stairs are at height $`0.50045`, outside a strip that reaches to $`0.49945`. And
the walker can come up by one stair and leave by another. So the cap is no dead end, and the argument of
Chapter 4 does not apply. We have to show in another way that the walker always comes back to the floor
it came from.

(These numbers are rounded, and the height $`0.49945` belongs to the choice $`T=0.853` in the next
section.)

# Count the visit as no climb

%%%
tag := "count-the-visit-as-no-climb"
number := false
%%%

Look at what a visit to the cap does to the counter. The walker comes up a stair, and $`h` goes up by
one. From the cap there are only two ways on. One is a stair down, and then $`h` goes down by one, back
to where it was. The other is the vertical step, straight down to a copy of the cap, one unit lower,
which leaves $`h` as it is. From this lower cap the only way on is back up. A stair down would end far
outside the window. A stair up would really have raised $`h` by two, and all would be lost. But it too
ends outside the window, though from the corner of the lower cap it misses only just.

So a visit to the two caps is a detour, and it ends on the floor where it began. We give both caps the
mark $`+1`, and agree to count $`h` minus the mark. A stair into a cap raises $`h` by one and the mark by one, and the corrected counter
does not move. The caps at the bottom of the window, and their copies one unit higher, get the mark
$`-1`. All other stairs join two unmarked points, and these stand in the strip.

For tenths there is no vertical step, and the copies are not needed.

In the example the two stairs from the cap belong to a wall: the lines for stairs between these two
floors are at the heights $`0.50045` and $`-0.49955`, and none is in the strip. With the corrected
counter these two stairs no longer lead to another floor, and no other stair stands on this wall. All
walks from the start $`v=0.854i` together reach 64 positions. The start itself has the mark $`+1`, so
let us count $`h` minus the mark from its value there. Then the corrected counter runs from $`0` down to
$`-7`, and the wall is what stops it from going above $`0`. It is the only wall between the floors
$`-60` and $`60`. The walks stop long before they come to a wall below, because the window has no more
places that can be reached. _(Numerical.)_

The next statement lists what is used. The shape of a step is its pair (height, sideways) of
absolute values. The cap begins at a height $`T` just below $`H`, and $`w` bounds how far it reaches
sideways. The number $`\rho` will be half the critical radius.

:::theorem "cap_barriers" (lean := "TDCSG.CriticalRadius.finite_GG_of_cap_barriers, TDCSG.CriticalRadius.CapDirection") (uses := "normalized_walk, walk_to_orbit, projected_walls, two_projections")
Let $`n\ge1` and $`0\le r<2\rho`. Let $`A,B>0` with $`A/B` irrational, let $`U`, $`V` and $`w\ge0` be real
numbers, and put $`H=(A+B)/2`. Suppose that some $`\zeta` with $`\zeta^n=1` is not real, and that every
$`u` with $`u^n=1` has one of the shapes $`(0,1)`, $`(A,U)`, $`(B,V)` and, if vertical steps are
allowed, $`(1,0)`. If they are allowed, let $`1` be a whole multiple of $`B`. Suppose further:

1. $`H>\frac12` and $`\rho^2\le H^2+w^2`;
2. $`\rho\le1-w`, $`2w<U` and $`\rho\le H+A`;
3. if vertical steps are allowed, $`H-1+A>0` and $`\rho^2\le(H-1+A)^2+(U-w)^2`;
4. either $`\rho\le V-w`, or vertical steps are not allowed and $`B<H`, $`w<V` and
   $`\rho^2\le(H-B)^2+(V-w)^2`.

Then $`GG_n(r)` is finite.
:::

:::proof "cap_barriers"
Put $`R=r/2<\rho`. Write $`y` for the height and $`x` for the sideways position of a point $`v`, so
that $`v=x+iy`.

*Where the cap begins.* With $`R` in place of $`\rho`, the inequalities between $`\rho` or $`\rho^2`
and another number become strict. They stay true when $`H` is replaced by a slightly smaller number.
So there is $`T<H` with

* $`T>\frac12` and $`R^2<T^2+w^2`;
* $`R<1-w` and $`R<T+A`;
* $`T-1+A>0` and $`R^2<(T-1+A)^2+(U-w)^2`, if vertical steps are allowed;
* $`R<V-w`, or else vertical steps are not allowed, $`B<T`, $`w<V` and
  $`R^2<(T-B)^2+(V-w)^2`.

In particular $`R<1`.

*The marks.* Give $`v` the mark $`+1` if $`|x|\le w` and either $`y\ge T`, or vertical steps are allowed
and $`T-1\le y\le R-1`. Give $`v` the mark $`-1` if $`-v` has the mark $`+1`. All other points have mark
$`0`. No point gets both marks. The first condition puts $`y` above $`\frac12` or between
$`-\frac12` and $`0`, both strictly; the second puts it below $`-\frac12` or strictly between $`0` and
$`\frac12`. A point of the window with $`y\ge T` has $`x^2\le R^2-T^2<w^2`, so it is marked. Hence every
unmarked point of the window satisfies $`|y|<T`.

*Steps from a point with mark $`+1`.* Let $`v` have the mark $`+1`, and let $`v'=x'+iy'` be the other
end of a step in the window. We go through the shapes.

* Shape $`(0,1)`. Then $`|x'|\ge1-|x|\ge1-w>R`, which is impossible.
* Shape $`(1,0)`. Then $`x'=x`. If $`y\ge T`, then $`y+1>R`, so $`y'=y-1`, which lies between $`T-1` and
  $`R-1`. If $`T-1\le y\le R-1`, then $`y-1\le R-2<-R`, so $`y'=y+1\ge T`. In both cases $`v'` has the mark
  $`+1`, and the height changes by a multiple of $`B`.
* Shape $`(A,U)`. Then $`|x'|\ge U-w>w`, so $`v'` is unmarked. Suppose that $`y'=y+A`. If $`y\ge T`, then
  $`y'\ge T+A>R`, which is impossible. If $`y\ge T-1` and vertical steps are allowed, then
  $`y'\ge T-1+A>0` and $`|v'|^2\ge(T-1+A)^2+(U-w)^2>R^2`, which is impossible. So $`y'=y-A`.
* Shape $`(B,V)`. Then $`|x'|\ge V-w`. If $`V-w>R`, this is impossible. Otherwise vertical steps are not
  allowed, so $`y\ge T` and $`y'\ge T-B>0`, and $`|v'|^2\ge(T-B)^2+(V-w)^2>R^2`, which is impossible.

So in every possible case the change of height is $`A\,(\sigma(v')-\sigma(v))+Bk` with an integer
$`k`. The map $`v\mapsto-v` carries steps to steps and changes the sign of heights and marks, so the
same holds for steps from a point with mark $`-1`, and by reading a step backward also for steps that
end at a marked point.

*Steps between unmarked points.* If the change of height is not $`\pm A`, it is $`0`, $`\pm B` or
$`\pm1`, a multiple of $`B`, as required for the first kind of {bpref "projected_walls"}[]. If it is
$`\pm A`, both ends have heights strictly between $`-T` and $`T`, so the midpoint has a height strictly
between $`-\left(T-\frac A2\right)` and $`T-\frac A2`. With $`\eta=H-T>0` we have
$`T-\frac A2=\frac B2-\eta`, as required for the second kind.

So by {bpref "projected_walls"}[] the walk set of every point of the window has finitely many
heights. By {bpref "two_projections"}[] it is finite, and by {bpref "walk_to_orbit"}[] the group is
finite.
:::

# A second direction

%%%
tag := "a-second-direction"
number := false
%%%

The walls limit the heights of the walker, not its place: there could still be infinitely many places
at the same height. So turn the picture by an eighth, or by a tenth or a twelfth. The turned walk is a
walk of the same kind, in the same window, and the walls limit its heights too. A point is known when
its height is known in the upright picture and in the turned one. For fifths we needed walls for five
counters. Here two directions are enough.

:::lemma_ "two_projections" (lean := "TDCSG.CriticalRadius.finite_normalizedWalk_of_finite_im_image") (uses := "normalized_walk")
Let $`n\ge1`, and let $`\zeta` be a number that is not real, with $`\zeta^n=1`. If for every $`p` with
$`|p|\le R` the points of the walk set of $`p` have finitely many heights, then every such walk set is
finite.
:::

:::proof "two_projections"
Multiplication by $`\zeta` keeps absolute values, and it carries a step along $`u` to a step along
$`u\zeta`, where $`(u\zeta)^n=1`. So it maps the walk set of $`p` into the walk set of $`p\zeta`. For
$`v` in the walk set of $`p`, there are thus finitely many values of $`\operatorname{Im}v` and finitely
many values of $`\operatorname{Im}(v\zeta)`. These two numbers determine $`v`: since
$`\operatorname{Im}(v\zeta)=\operatorname{Re}v\cdot\operatorname{Im}\zeta+\operatorname{Im}v\cdot\operatorname{Re}\zeta`
and $`\operatorname{Im}\zeta\ne0`, they give $`\operatorname{Re}v`.
:::

# The exact critical radii

%%%
tag := "even-exact-radii"
number := false
-- Figure place: "The three caps" (notes/storyboards.md, chapter 7, still): the caps of the three orders side by
-- side, with the corners of the table. It stands under the table.
%%%

What is left is to put in numbers. For each order there is a corner of the cap, at height $`H` and
sideways distance $`w`, that lies exactly on the rim of the window when the radius is critical.

:::table +header
*
  * Order
  * $`H`
  * $`w`
  * Half the critical radius
*
  * 8
  * $`\frac{2+\sqrt2}4\approx0.8536`
  * $`\frac{3\sqrt2-4}4\approx0.0607`
  * 0.8557
*
  * 10
  * $`\frac{\sin72^\circ+\sin36^\circ}2\approx0.7694`
  * $`\frac{2\varphi-3}4\approx0.0590`
  * 0.7717
*
  * 12
  * $`\frac{1+\sqrt3}4\approx0.6830`
  * $`\frac{9-5\sqrt3}4\approx0.0849`
  * 0.6883
:::

:::theorem "other_finite" (lean := "TDCSG.CriticalRadius.finite_GG_eight_of_lt, TDCSG.CriticalRadius.finite_GG_ten_of_lt, TDCSG.CriticalRadius.finite_GG_twelve_of_lt") (uses := "cap_barriers, disjoint_disks")
The group $`GG_8(r)` is finite for every $`r<\sqrt{10-5\sqrt2}`, the group $`GG_{10}(r)` for every
$`r<\sqrt{4-\varphi}`, and the group $`GG_{12}(r)` for every $`r<\sqrt{40-22\sqrt3}`.
:::

:::proof "other_finite"
For $`r<0` the group is finite by {bpref "disjoint_disks"}[]. For $`r\ge0` we check the conditions of
{bpref "cap_barriers"}[], with $`\rho` half the radius in question.

*Order 8.* Here $`A=U=\frac{\sqrt2}2` and $`B=1`, vertical steps are allowed, and
$`w=\frac{3\sqrt2-4}4`. The shape $`(B,V)` does not occur, and we may put $`V=1`. The ratio
$`A/B=\frac{\sqrt2}2` is irrational, and $`\zeta=i` is not real. We have
$`\rho^2=\frac{10-5\sqrt2}4=\frac{40-20\sqrt2}{16}`, and
$$`H^2+w^2=\frac{(6+4\sqrt2)+(34-24\sqrt2)}{16}=\rho^2,`
$$`(H-1+A)^2+(U-w)^2=\frac{(3\sqrt2-2)^2+(4-\sqrt2)^2}{16}=\frac{(22-12\sqrt2)+(18-8\sqrt2)}{16}=\rho^2.`
The other conditions are strict: $`H\approx0.854>\frac12`, $`1-w\approx0.939`, $`V-w\approx0.939` and
$`H+A\approx1.561` exceed $`\rho\approx0.856`, $`2w\approx0.121<U`, and $`H-1+A\approx0.561>0`.

*Order 10.* Here $`A=\sin72^\circ=\varphi B` with $`B=\sin36^\circ` and $`B^2=\frac{3-\varphi}4`, and
$`U=\frac{\varphi-1}2`, $`V=\frac\varphi2`. Vertical steps are not allowed, and
$`w=\frac{2\varphi-3}4`. The ratio $`A/B=\varphi` is irrational, and $`\zeta=\exp(2\pi i/5)` is not
real. We have $`\rho^2=\frac{4-\varphi}4=\frac{16-4\varphi}{16}`. From $`1+\varphi=\varphi^2` we get
$`H=\frac{\varphi^2B}2` and $`H-B=\frac{(\varphi-1)B}2`. With $`\varphi^4=3\varphi+2` and
$`(\varphi-1)^2=2-\varphi`,
$$`H^2+w^2=\frac{(3\varphi+2)(3-\varphi)+(2\varphi-3)^2}{16}=\frac{(4\varphi+3)+(13-8\varphi)}{16}=\rho^2,`
$$`(H-B)^2+(V-w)^2=\frac{(2-\varphi)(3-\varphi)+9}{16}=\frac{(7-4\varphi)+9}{16}=\rho^2.`
The other conditions are strict: $`H\approx0.769` exceeds $`\frac12` and $`B\approx0.588`,
$`1-w\approx0.941` and $`H+A\approx1.720` exceed $`\rho\approx0.772`, $`2w\approx0.118<U\approx0.309`, and
$`w<V`.

*Order 12.* Here $`A=V=\frac{\sqrt3}2` and $`B=U=\frac12`, vertical steps are allowed with
$`1=2B`, and $`w=\frac{9-5\sqrt3}4`. The ratio $`A/B=\sqrt3` is irrational, and $`\zeta=i` is not real.
We have $`\rho^2=\frac{40-22\sqrt3}4=\frac{160-88\sqrt3}{16}`, and
$$`H^2+w^2=\frac{(4+2\sqrt3)+(156-90\sqrt3)}{16}=\rho^2,`
$$`(H-1+A)^2+(U-w)^2=\frac{(3\sqrt3-3)^2+(5\sqrt3-7)^2}{16}=\frac{(36-18\sqrt3)+(124-70\sqrt3)}{16}=\rho^2.`
The other conditions are strict: $`H\approx0.683>\frac12`, $`1-w\approx0.915`, $`V-w\approx0.781` and
$`H+A\approx1.549` exceed $`\rho\approx0.688`, $`2w\approx0.170<U`, and $`H-1+A\approx0.549>0`.
:::

Together with Chapter 6 this settles the three orders.

:::theorem "other_exact" (lean := "TDCSG.CriticalRadius.criticalRadius_eight, TDCSG.CriticalRadius.criticalRadius_ten, TDCSG.CriticalRadius.criticalRadius_twelve") (uses := "other_upper, other_finite, matching_order_attainment, critical_radius_of_iff")
The critical radii for matching orders 8, 10 and 12 are
$`\sqrt{10-5\sqrt2}`, $`\sqrt{4-\varphi}` and $`\sqrt{40-22\sqrt3}` respectively.
At each of these orders the group is finite for every radius strictly below its cutoff.
:::

:::proof "other_exact"
Below the stated radius the group is finite by {bpref "other_finite"}[]. From the stated radius on it
is infinite, because by {bpref "other_upper"}[] some orbit is. So it is finite exactly below the stated
radius, and {bpref "critical_radius_of_iff"}[] says that this radius is the critical one.
:::

# At the critical radius

%%%
tag := "even-at-the-critical-radius"
number := false
%%%

For fifths the walls disappear at the critical radius because the dead ends do. What gives way here?

Take eighths, and look at the step that must not happen: a stair up from the lower cap. The corner of
the lower cap is at height $`H-1\approx-0.146`, a distance $`w\approx0.061` to the side of the middle. The
stair up from there, across the middle, ends at height $`0.561` and $`0.646` to the other side. Its end
is at distance $`0.8557` from the center, exactly half the critical radius. In smaller disks this end is
outside the window. As the radius grows, the rim comes up to it, and at the critical radius it arrives.
At the same moment the rim reaches the corner of the upper cap. Both equalities are in the
proof of {bpref "other_finite"}[], and with them the margin $`\eta` is gone. For tenths the forbidden step
is another one, from the cap down by $`B`, but it too arrives at the rim at the critical radius.

So the argument works right up to the critical radius and not beyond. No better argument could go
further, because at the critical radius Chapter 6 gives a point with infinitely many places.

# Side remarks

%%%
tag := "walls-again-remarks"
number := false
-- TODO(credit): the thread links below go to pages, not to single posts. The repository records no link to the
-- single posts by will_57 (2 February 2022, 22 June 2022) or to the older posts that the manual by Engel excerpts.
%%%

*Who asked, and what was known.*

* The question whether an infinite group must have a point with infinitely many places was called open
  in February 2022 by the forum member will\_57, who suggested showing that the points with at most
  $`k` places form an open set
  ([page 11 of the thread](http://web.archive.org/web/20230429111332/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=500)).
  The lemma {bpref "nearby_orbits"}[] is a form of this step. The question is also asked in the
  [2023 paper](https://arxiv.org/abs/2302.12950), which records the belief that the group is infinite
  at the critical radius itself. We found no earlier proof of either.
* will\_57 also asked how infinite orbits inside the disks and on the rim are related, and proved that
  an infinite orbit that avoids both circles comes arbitrarily close to them (pages 155 and 162 to 164 of
  D. Engel's [Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf)). As
  the points with an infinite orbit form a closed set, this gives a second proof of the last statement
  of {bpref "matching_order_attainment"}[].
* That the group is finite below the critical radius was not known in June 2022 even for fifths, as
  will\_57 wrote then
  ([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).
  We found no earlier proof for any of the orders 5, 8, 10 and 12. The closed forms themselves are
  older; Chapter 6 says whose they are.

*The critical radii are algebraic.* Each of them is a root of a polynomial of degree four with
whole-number coefficients: $`X^4-20X^2+50` for order 8, $`X^4-7X^2+11` for order 10 and
$`X^4-80X^2+148` for order 12. The polynomial of order 10 is also that of order 5, whose critical radius
$`\sqrt{3+\varphi}` is another of its roots. In Lean these are
`TDCSG.CriticalRadius.isAlgebraic_criticalRadius_eight` and its companions, in the file
{repoFile "TDCSG/CriticalRadius/Algebraicity.lean"}[on the rational quartic polynomials].

*The names in Lean.* The heights are imaginary parts, $`H` is `(A + B) / 2`, $`w` is called `Y`, and half
the critical radius is `Rc`. What the page calls a vertical step is controlled there by a proposition
named `horizontal`, since the height is the first coordinate. A shorter account in the same terms as the
Lean proof is the note {repoFile "notes/coordinate-barriers.md"}[on coordinate barriers].

*Why not order 7?* For order 7, close to the critical radius, one counter has no walls at all, even if it
may be corrected by a bounded amount. _(Proved on paper.)_ {ref "known-barrier"}[Chapter 8] has the exact
statement and its proof.

# What a certificate adds

%%%
tag := "certificates"
number := false
%%%

There is another way to prove that a group is finite at one given radius: let a computer find all the
cuts. It needs no walls and works for every order, one radius at a time.

A cut-set certificate is a finite union of arcs of circles of radius $`r` that contains both
boundary circles, is mapped into itself by both generators and their inverses, and meets the boundary
circles in a controlled way: no carrying circle is tangent to a boundary circle, and every arc endpoint
on a boundary circle is also the endpoint of an arc that enters that disk. The certificate
theorem says that such a certificate at radius $`r` makes the group finite at $`r`, and by
monotonicity at every smaller radius. It is Theorem 4.2, “finiteness certificate”, of the note
{repoFile "notes/proofs/critical-radius-n5.md"}[Bounds on the critical radius of GG₅]
(`notes/proofs/critical-radius-n5.md` in the repository), a written proof that is not part of
this site. The theorem holds for every order, and the note has an independent referee report in
the repository. It has no Lean counterpart: the library contains
neither the theorem nor a definition of a certificate.

The search and verification programs are separate. The checker reads a finished certificate
and tests its closure conditions using exact arithmetic without floating point. The
{repoFile "notes/certificates.md"}[certificate records]
give input radii, commands and file checksums. These computations describe cut sets at
specific subcritical radii. The Lean finiteness proofs cover the full subcritical ranges
at orders 5, 8, 10 and 12.

The note on {repoFile "notes/relative-certificates.md"}[relative certificates] records a
weaker kind of certificate, computed at the radius of the closed form itself. It fixes windows:
small closed regions of the plane, one around each lattice point on the two boundary circles. (These are
not the window of this chapter.) A
relative certificate is a finite union of arcs of circles of radius $`r` that contains the
boundary circles and the boundaries of the windows, and is mapped into itself by the generators
and their inverses outside the windows. It does not prove finiteness by itself. It bounds the
number of points that can be reached from a given point by moves whose intermediate points stay
outside the windows, for every smaller radius at once, and so reduces finiteness to bounding how
many points of an orbit lie in the windows. This approach gives questions about the finer
structure of the return maps near the critical radius.
