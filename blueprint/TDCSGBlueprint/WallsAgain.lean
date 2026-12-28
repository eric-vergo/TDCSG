/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import VersoManual
import VersoBlueprint
import TDCSGFigures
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
-- Film "One wall per direction" (notes/storyboards.md, Chapter 7): `one-wall`, in 14 steps.
-- Step 1 belongs to the section watch-the-height, steps 2 to 4 to two-counters-and-a-wall, steps 5 and 6 to
-- a-corner-beyond-the-wall, steps 7 to 9 to count-the-visit-as-no-climb, steps 10 and 11 to
-- a-second-direction, steps 12 to 14 to even-at-the-critical-radius.
-- The numbers in the text are those of r = 1.71, start 0.854 i, T = 0.853.
-- At r = 1.70 no stair leaves the strip, so the correction would not be needed.
%%%

_Do walls also explain where eighths, tenths and twelfths stop being finite?_

In Chapter 6 some point has infinitely many places as soon as the radius reaches a certain value,
$`\sqrt{10-5\sqrt2}\approx1.7114` for eighths. Below it every point has finitely many places. The reason
is again a wall, a floor no walk can pass. But in one tiny corner of the picture the argument of
Chapter 4 fails, and we have to count more cleverly. Eighths are the example.

:::figure TDCSGFigures.FilmFigures.oneWall (label := "one-wall") (alt := "Above, a circular window with a walk whose steps are eighths of a turn apart. Below, nine shelves, the floors of the walk. On floor 0 the lines on which stairs stand miss the strip in the middle of the window, so it is a wall. The walker still climbs from it, to a small cap at the top of the window, and always comes back down to floor 0. When this visit is not counted, the walk never passes the wall. At the critical radius a visit can climb two floors.")
_One wall per direction._ Above, the window at $`r=1.71`, with the walk from the point $`0.854\,i` for turns by an
eighth. Bold steps are stairs. The midpoint of a stair up from a floor lies on one of the horizontal lines
of that floor. The caps are only $`0.002` deep and are drawn deeper, and also wider except in the last three
steps. Below, the floors, with the walker under its place in the window; when all places are shown, they
stand on their counted floors. The next wall below is floor $`-577`. The last two steps end at a radius less
than $`10^{-8}` below the critical one.
:::

The next section gives the reason why it is enough to look at one point. The ones after it go through the film.

# One point at a time

%%%
tag := "one-point-at-a-time"
number := false
%%%

For fifths we found one bound for the places of all points, and that made the group finite. Here
we only show that each point has finitely many places. That is enough, because a nearby point can
visit only nearby places.

Take a point $`p` with finitely many places. Those outside a disk are a little way off its rim.
Now start at a point $`q` very close to $`p`, and make the disks slightly larger. If a disk turns
$`q`, it also turns $`p`. If it misses $`q`, then $`q` stays beside the same place of $`p`. So $`q`
always keeps the same small distance from some place of $`p`, and the short line between them only
turns by $`n`ths of a full turn. It has at most $`n` directions, so $`q` has at most $`n` times as
many places as $`p`.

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

So there is no last radius with a finite group: at the critical radius itself the group is infinite.

:::theorem "matching_order_attainment" (lean := "TDCSG.infinite_GG_iff_exists_infinite_orbit, TDCSG.infiniteRadii_eq_Ici, TDCSG.exists_infinite_orbit_on_boundary_criticalRadius") (uses := "critical_radius_def, group_orbit, two_disk_finite, nearby_orbits, infinite_of_orbit, radius_monotonicity")
For matching rotation orders and a common radius, the group is infinite exactly when some
orbit is infinite. If the group is infinite at some radius, then the set of radii with an
infinite group is the closed half-line beginning at the critical radius, and at the critical
radius there is then a point on a disk boundary with an infinite orbit.
:::

:::proof "matching_order_attainment"
*Infinite group, infinite orbit.* An infinite orbit forces an infinite group. Conversely, suppose that
every orbit at radius $`r` is finite. By {bpref "nearby_orbits"}[] the group is finite at some radius
$`s>r`, and by {bpref "radius_monotonicity"}[] it is finite at $`r`.

*The closed half-line.* By monotonicity, every radius larger than a radius with an infinite group has
an infinite group too. So the radii with an infinite group form a half-line from the critical radius $`\rho` on, with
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

# Watch only the height

%%%
tag := "watch-the-height"
number := false
%%%

In Chapter 3 the point stood still and the disk centers walked around it. Now hold the center in use
still and let the point walk, again at half scale and turned back after each move. A change of center
is a step of length $`1`, in one of the directions of an $`n`th of a turn. The _window_, where the
walker must stay, is now a disk of radius $`r/2` about $`0`.

:::definition "normalized_walk" (lean := "TDCSG.CriticalRadius.NormalizedStep, TDCSG.CriticalRadius.normalizedWalk")
Let $`R` be a real number and $`n` an order. A _step_ joins two points $`v` and $`v'` with
$`|v|\le R`, $`|v'|\le R` and $`v'=v+u` or $`v'=v-u`, where $`u^n=1`. The _walk set_ of a point is the
set of all points that can be reached from it by finitely many steps.
:::

The place of the walker, the disk and the turn together give the place of the point.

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

Now watch only the _height_ of the walker, the imaginary part of $`v`. For eighths a step has one of
eight directions. Two are level. Four are slanted and change the height by
$`A=\frac{\sqrt2}2\approx0.707`, up or down. Two are vertical and change it by $`B=1`. The ratio
$`A/B` is irrational.

# Two counters and a wall

%%%
tag := "two-counters-and-a-wall"
number := false
%%%

Let $`h` count the steps of height $`A`, up minus down, and let $`k` count the climbs by $`B` in the
same way. A walker that starts at height $`y_0` is then at height $`y_0+hA+kB`. The value of $`h` is the
_floor_, as in Chapter 4, and a step of height $`A` is a *stair* between two floors.

The stair from floor $`m` to floor $`m+1` has its midpoint at height
$`y_0+\left(m+\frac12\right)A+kB` for a whole number $`k`. So for each floor the midpoints lie on evenly
spaced horizontal lines, a distance $`B` apart: the comb of Chapter 4, lying on its side. One floor up,
the comb has moved by $`A`, an irrational part of its spacing.

Suppose that all stairs had their midpoints in the _strip_ of heights between $`-\left(\frac B2-\eta\right)`
and $`\frac B2-\eta`, for some $`\eta>0`. The strip is a little narrower than the spacing, so on some
floors no line falls into it. Such a floor has no stair up: it is a wall. As in Chapter 4, the
irrational shift brings walls again and again, above and below. Caught between two of them, $`h` takes
finitely many values. Then so does $`k`, because the window has bounded height.
{bpref "projected_walls"}[A theorem below] has the proof.

# A corner beyond the wall

%%%
tag := "a-corner-beyond-the-wall"
number := false
%%%

Do all stairs have their midpoints in the strip? The highest stair hangs from the top of the window, at
height $`\frac r2`, so its midpoint has height at most $`\frac r2-\frac A2`. This is less than
$`\frac B2` as long as the window stays below the height
$$`H=\frac{A+B}2\approx0.8536,`
that is, for $`r<A+B\approx1.7071`. Between this radius and the critical one a small _cap_ appears at
the top of the window, and a stair from the cap can have its midpoint outside the strip.

For fifths such a stair ended in a dead end. Here it need not. Take $`r=1.71`, and let the cap begin a
little below $`H`, at height $`0.853`. This fixes the margin $`\eta`: a stair hanging from height $`0.853`
has its midpoint at $`0.853-\frac A2\approx0.49945`, and there the strip ends. Now start in the cap, at
$`v=0.854i`. Three steps stay in the window:

* two stairs down, one to the left and one to the right, which end at height $`0.147`;
* the vertical step, straight down to height $`-0.146`.

The midpoints of the two stairs are at height $`0.50045`, outside the strip. And the walker can
come up by one stair and leave by the other. (The numbers are rounded.)

# Count the visit as no climb

%%%
tag := "count-the-visit-as-no-climb"
number := false
%%%

What does a visit to the cap do to the counter? The walker comes up a stair, and $`h` goes up by one.
There are only two ways on:

* A stair down. Then $`h` goes down by one, back to where it was.
* The vertical step, to a copy of the cap one unit lower. It leaves $`h` as it is. From this lower cap
  the only way is back up, because a stair up or down ends outside the window. (A stair up would
  raise $`h` a second time.)

So the visit ends on the floor where it began, and we do not count it. Give both caps the
_mark_ $`+1`, and count $`h` minus the mark. A stair into the cap raises both by one, and the
corrected counter does not move. The caps at the bottom of the window, and their copies one unit higher,
get the mark $`-1`. All other points have mark $`0`, and the stairs between them have their midpoints in
the strip. So the walls work again.

In the theorem, steps of the first kind leave the corrected counter alone, and those of the second kind
are stairs in the strip.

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

In the example the stairs from the cap stand on a wall: the nearest lines of their comb, at heights
$`0.50045` and $`-0.49955`, are both outside the strip. The corrected counter ignores these stairs, and
no other stair stands there. The walks from $`0.854i` reach 64 positions. The corrected counter starts at
$`-1`, goes down as far as $`-8`, and never goes above $`-1`. _(Numerical.)_

# A second direction

%%%
tag := "a-second-direction"
number := false
%%%

There could still be infinitely many places at the same height. So turn the picture by an eighth. The
turned walk is a walk of the same kind, in the same window, and the walls limit its heights too. The two
heights together fix the point. (For fifths we needed five counters.)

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

# Eighths, tenths and twelfths

%%%
tag := "even-exact-radii"
number := false
-- Figure place: "The three caps" (notes/storyboards.md, chapter 7, still): the caps of the three orders side by
-- side, with the corners of the table. It stands under the table.
%%%

For tenths and twelfths the argument is the same, with other numbers and small differences. The table
gives the _shape_ of each step: its height and its sideways part, both without sign. The cap has a corner
at height $`H=\frac{A+B}2` and sideways distance $`w`, which lies on the rim of the window exactly when
the radius is critical.

:::table +header
*
  * Order
  * Steps
  * $`A`
  * $`B`
  * Corner $`(H,w)`
  * Half the critical radius
*
  * 8
  * $`(0,1)`, $`(A,A)`, $`(1,0)`
  * $`\frac{\sqrt2}2\approx0.707`
  * $`1`
  * $`(0.8536,\,0.0607)`
  * 0.8557
*
  * 10
  * $`(0,1)`, $`\left(A,\frac{\varphi-1}2\right)`, $`\left(B,\frac\varphi2\right)`
  * $`\sin72^\circ\approx0.951`
  * $`\sin36^\circ\approx0.588`
  * $`(0.7694,\,0.0590)`
  * 0.7717
*
  * 12
  * $`(0,1)`, $`\left(A,\frac12\right)`, $`\left(B,\frac{\sqrt3}2\right)`, $`(1,0)`
  * $`\frac{\sqrt3}2\approx0.866`
  * $`\frac12`
  * $`(0.6830,\,0.0849)`
  * 0.6883
:::

(The last two columns are rounded; the exact values are in the proof of {bpref "other_finite"}[a theorem
below].)

For both new orders the steps of height $`B` are slanted, and one that starts in a cap must end outside
the window. Tenths have no vertical step, so their caps need no copies. For twelfths the vertical step
has height $`1=2B` and counts twice in $`k`. The ratio $`A/B` is $`\varphi` for tenths and $`\sqrt3` for
twelfths, again irrational.

The next theorem asks that the cap is narrow, and that every step that would spoil the count ends outside
the window. The number $`\rho` will be half the critical radius.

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

For eighths, what gives way is the step that must not happen, the stair up from the lower cap. From the
corner of the lower cap it leads across the middle to a point at distance $`0.8557` from the center,
exactly half the critical radius. In smaller disks this end is outside the window. At the critical radius
the rim arrives there, and also at the corner of the upper cap. (The proof of
{bpref "other_finite"}[the finite half] has both equalities.) Nothing is left for the margin $`\eta`. For
twelfths the same step gives way, for tenths the step from the cap down by $`B`.

No argument could go further, because at the critical radius Chapter 6 gives a point with infinitely many
places. {ref "known-barrier"}[Chapter 8] explains why such walls do not settle order 7.

# Side remarks

%%%
tag := "walls-again-remarks"
number := false
-- TODO(credit): the thread links below go to pages, not to single posts. The repository records no link to the
-- single posts by will_57 (2 February 2022, 22 June 2022) or to the older posts that the manual by Engel excerpts.
%%%

* *Infinite group, infinite orbit.* In February 2022 the forum member will\_57 called it open whether an
  infinite group must have a point with infinitely many places, and suggested showing that the points
  with at most $`k` places form an open set
  ([page 11 of the thread](http://web.archive.org/web/20230429111332/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=500)).
  {bpref "nearby_orbits"}[Our first lemma] is a form of this step. The
  [2023 paper](https://arxiv.org/abs/2302.12950) also asks this, and records the belief that the
  group is infinite at the critical radius itself. We found no earlier proof of either.
* *Orbits and the rim.* will\_57 also proved that an infinite orbit that avoids both circles
  comes arbitrarily close to them (pages 155 and 162 to 164 of D. Engel's
  [Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf)). With the closed
  set of {bpref "nearby_orbits"}[the lemma], this gives a second proof of the last statement of
  {bpref "matching_order_attainment"}[the first theorem].
* *Finite below the critical radius.* This was not known in June 2022 even for fifths, as will\_57 wrote
  ([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).
  We found no earlier proof for orders 5, 8, 10 and 12. The closed forms are older; see Chapter 6.
* *The critical radii are algebraic*, roots of $`X^4-20X^2+50` for order 8, $`X^4-7X^2+11` for
  orders 10 and 5, and $`X^4-80X^2+148` for order 12. In Lean:
  {repoFile "TDCSG/CriticalRadius/Algebraicity.lean"}[`isAlgebraic_criticalRadius_eight` and its companions].
* *Names in Lean.* $`w` is `Y`, and half the critical radius is `Rc`. Vertical steps are called
  `horizontal`, since the height is the first coordinate there, as in the note
  {repoFile "notes/coordinate-barriers.md"}[on coordinate barriers].
* *Certificates.* A computer can prove a group finite at one given radius $`r`, and so at every smaller one, by
  finding finitely many arcs of circles of radius $`r` that together contain both rims, are mapped into
  themselves by the turns, and meet the rims in a controlled way: Theorem 4.2 of the note
  {repoFile "notes/proofs/critical-radius-n5.md"}[on the critical radius of order 5].
  _(Proved on paper, for every order.)_ There are {repoFile "notes/certificates.md"}[computed examples] and
  weaker {repoFile "notes/relative-certificates.md"}[relative certificates], which do not prove finiteness
  alone.
