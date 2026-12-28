/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigures
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Five.LensTip

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Walls" =>

%%%
tag := "walls"
htmlSplit := .never
-- Film 4.1, "A dead end" (notes/storyboards.md): `a-dead-end`.
%%%

_Can a counter run away?_

In the last chapter the journey of a point became a walk from center to
center, and each center got a label of five whole numbers $`n_0,\ldots,n_4`. Call them its
_counters_. The centers of the walk never leave the window, a small circle around the point. The
counters might: the label $`(10,-8,3,3,-8)` has large counters, and its center is only
$`\sqrt5/\varphi^5\approx0.20` away from the start.

If all five counters stay between fixed bounds, there are finitely many centers, and the point has
finitely many places. So the finite half of the theorem comes down to one question. Below the
critical radius $`R=\sqrt{3+\varphi}`, what stops a counter?

:::figure TDCSGFigures.FilmFigures.aDeadEnd (label := "a-dead-end") (alt := "A circular window with six centers, one in the middle joined to five around it. A walker goes from the center on the left to the middle and on to a center just inside the rim. Four dashed steps from there end outside the window, and the walker goes back to the middle.")
_A dead end._ The window of the walk of {ref "centers-frames"}[Chapter 3], at $`r=2.13` and $`x=0.93`, with
its six centers. A disk is a left center, a square a right one, and the filled point with a halo is the
walker. A dashed step ends outside the window, at an open ring. The round inset enlarges the place where
the walker stands: it is $`0.0076` inside the rim. The other four outer centers are dead ends too; we
follow this one.
:::

The second step of this walk leads from the middle of the window to its rim. Every other step from there
leaves the window, so the only way on is back. Call a center with exactly one neighbor a _dead end_.
Why is this center one? The answer has two parts: where a step can stand, and which steps end
badly.

# Floors and stairs

%%%
tag := "floors"
number := false
-- Film 4.2, "Floors and stairs" (notes/storyboards.md): `floors-and-stairs`.
%%%

Watch one counter and forget the others. Think of its value as a _floor_ of a building. A step of the
walk changes exactly one counter, by one: up from a left center, down from a right center. So a step
that changes the watched counter is a _stair_ between two neighboring floors, and every other step
stays on its floor.

:::figure TDCSGFigures.FilmFigures.floorsAndStairs (label := "floors-and-stairs") (alt := "A circular window with six centers and a number beside each, the value of one counter: five times 0 and once minus 1. Below are two empty shelves. Copies of the centers go to them, five to floor 0 and one to floor minus 1. One step joins the two shelves, the stair.")
_Floors and stairs._ The six centers in the window, each with its counter $`n_2`, and the same centers sorted
by it. The places on the two shelves, and the bent steps there, are a choice of the drawing; only the
floor of a center has a meaning.
:::

In the film the watched counter is $`n_2`. The dead end $`e_0-e_2` is on floor $`-1`, and the five other
centers are on floor $`0`. The step between $`e_0-e_2` and $`e_0` is the stair that joins the two floors.

To get from floor $`0` to floor $`9`, a walk must use a stair at every floor in between. One floor
without a usable stair would stop it. This is what we look for.

# Where the stairs stand

%%%
tag := "stairs"
number := false
-- Film 4.3, "Where the stairs stand" (notes/storyboards.md): `where-stairs-stand`.
%%%

Watch counter $`j`. The steps that change it follow one arrow, $`\zeta^j`. Turn the picture so that this
arrow points to the right. A stair is
then a horizontal step of length $`1`, from a left center to the right center beside it. Mark its
midpoint. We only ask how far left or right of the window's center the midpoint is.

:::figure TDCSGFigures.FilmFigures.whereStairsStand (label := "where-stairs-stand") (alt := "A circular window with six centers turns until one of its steps, the stair, is horizontal. The midpoint of the stair is to the left of the window's center. More stairs appear, and all their midpoints lie on evenly spaced vertical lines. Floor by floor the lines slide to the right by the same amount. At the end five rows of short lines, one for each floor, stand above each other.")
_Where the stairs stand._ The same window, turned so that the arrow $`\zeta^2` points right. A stair goes
from a left center (disk) to a right center (square), and its midpoint is marked. The stairs that appear
are some of infinitely many; most of them do not fit in the window. From one floor to the next, each line
really moves by one whole spacing more than the picture shows, which gives the same set of lines. The
last picture shows a part of the lines of each floor, one floor above the other, with the window's center
on the dashed line.
:::

The five counters of a left center add up to zero (its weight is zero), and this leaves little choice. A step along the
watched arrow moves $`1` to the right. A step along either of the two neighboring arrows moves
$`0.309` to the right, and a step along either of the two far arrows moves $`0.809` to the left. So
only two sums matter: that of the two neighboring counters and that of the two far ones. On a given
floor the first sum fixes the second. One whole number $`k` is left, the first sum. Raising it by one
lowers the second by one and moves the stair by $`0.309+0.809=1.118` to the right.

:::lemma_ "stair_places" (lean := "TDCSG.Five.re_proj_mul_conj_dir") (uses := "center_projection")
Let $`L=\varphi-\tfrac12=\tfrac{\sqrt5}2`. Let $`n` be the label of a left center on floor $`m=n_j`, and
put $`k=n_{j+1}+n_{j-1}`, where the numbering of the counters goes round from $`4` to $`0`. Then
$`\operatorname{Re}(P(n)\zeta^{-j})=(1+\varphi/2)\,m+Lk`. So in a window with center $`x`, turned as
above, the midpoint of the stair from $`n` to $`n+e_j` lies at
$$`(1+\varphi/2)\,m+\tfrac12-\operatorname{Re}(x\zeta^{-j})+Lk`
to the right of the window's center.
:::

:::proof "stair_places"
Since $`P(n)\zeta^{-j}=\sum_i n_i\zeta^{i-j}`, the real part of $`P(n)\zeta^{-j}` is the sum of the
$`n_i\operatorname{Re}\zeta^{i-j}`. The real part of $`\zeta^{i-j}` is $`1` for $`i=j`, it is
$`c_1=(\varphi-1)/2\approx0.309` for $`i=j\pm1`, and $`c_2=-\varphi/2\approx-0.809` for $`i=j\pm2`. The
label of a left center has weight zero, so the two far counters add up to $`-m-k`, and the real part is
$`m+c_1k-c_2(m+k)=(1+\varphi/2)\,m+(c_1-c_2)\,k`. Here $`c_1-c_2=\varphi-\tfrac12=L`. The midpoint of
the stair is $`\tfrac12` farther to the right, and subtracting
$`\operatorname{Re}(x\zeta^{-j})` measures from the window's center.
:::

On one floor, then, the midpoints lie on evenly spaced vertical lines, like the teeth of a comb. The
spacing is $`L\approx1.118`. One floor up, every line moves by $`1+\varphi/2=\varphi L`. This is one
whole spacing and $`0.618` of another, so the comb looks as if it had slid by $`0.618` of its spacing.

For the window of the films and the counter $`n_2`, the line nearest to the window's center is
found at these places, rounded to three digits:

:::table +header (align := center)
*
  * Floor
  * −1
  * 0
  * 1
  * 2
  * 3
*
  * Nearest line
  * −0.557
  * 0.134
  * −0.293
  * 0.398
  * −0.029
:::

The line at $`-0.557` carries the stair from $`e_0-e_2` to $`e_0`. Not every line carries a stair. Both
ends of a stair must lie in the window, so its midpoint is at most $`r/2-1/2` from the vertical line through the window's center.

# Dead ends

%%%
tag := "lens"
number := false
-- Film 4.4, "The tip and the line" (notes/storyboards.md): `tip-and-line`.
%%%

Put a right center far to the right in the window. A walk goes backward along the arrows from a right
center, so the five steps from there are the five arrows reversed. One goes straight back to the
left, by $`1`. Two go farther to the right, by $`0.809`, and leave the window at once. The last two pull
back a little, by $`0.309`, and swing up or down. These two slanted steps decide whether the center is
a dead end.

Take the window and a copy of it, moved back by a slanted step. A center in both circles is a center
whose slanted step stays: the step starts in the window and ends in it. The part that the two circles
share is a _lens_.

:::figure TDCSGFigures.FilmFigures.tipAndLine (label := "tip-and-line") (alt := "A right center far to the right in a circular window has five steps, and only the straight one stays in the window. A second circle, the window moved back by a slanted step, slides out, and the two circles share a lens with a tip on the right. A vertical line stands just right of the tip, and beyond it lies a small green part of the window. As the disks grow, the tip moves to the line and touches it at the critical radius.")
_The tip and the line._ The window at $`r=2.13`, centered at the point we follow, with a right center (a
square). A full step ends in the window, a dashed one outside. The round inset enlarges the tip of the
lens and the edge of the window below it; green is the part of the window beyond the line. From the
sixth step on the radius $`r` changes, and the picture shows its value. The last picture is drawn at a
radius less than $`10^{-9}` below the critical one.
:::

The other slanted step has the same lens upside down, with its tip equally far to the right. So one line
serves both. It stands at $`\kappa-\eta` to the right of the window's center, where
$$`\kappa=\frac{2\varphi+1}4\approx1.059,\qquad \eta=\frac{3+\varphi-r^2}{16}.`
The first number is a fixed distance from the window's center. The second is the room to spare: it is positive below
the critical radius and zero at it.

:::lemma_ "lens_tip" (lean := "TDCSG.Five.re_le_of_mem_lens")
Let $`u` be a unit vector with real part $`c_1=(\varphi-1)/2`. If $`|v|\le r/2` and $`|v-u|\le r/2`,
then $`\operatorname{Re}(v)\le\kappa-2\eta`.
:::

:::proof "lens_tip"
Put $`t=\tfrac12-c_1` and $`v_*=1+tu`. Then $`\operatorname{Re}(v_*)=\kappa` and
$`|v_*|^2=|v_*-u|^2=(3+\varphi)/4`. Expanding about $`v_*` gives
$$`(1-t)|v|^2+t|v-u|^2=\frac{3+\varphi}4+2(\operatorname{Re}(v)-\kappa)+|v-v_*|^2.`
Here $`0<t<1`, and both moduli on the left are at most $`r/2`. So
$`2(\operatorname{Re}(v)-\kappa)\le r^2/4-(3+\varphi)/4=-4\eta`.
:::

So the tip stays at least $`\eta` to the left of the line. A right center on or beyond
this line can take neither slanted step, and the two forward steps leave the window as well: it is a dead
end if the straight step back stays in the window. A half turn exchanges the two kinds of centers and the
two directions, so the same holds for a left center equally far to the _left_. The type matters. A left
center far to the right need not be a dead end.

:::lemma_ "sharp_lens" (lean := "TDCSG.Five.div_two_lt_norm_sub_of_le_re") (uses := "lens_tip")
Let $`0\le r<R`, and let $`u` be a unit vector with real part $`c_1=(\varphi-1)/2` or
$`c_2=-\varphi/2`. If $`|v|\le r/2` and $`\operatorname{Re}(v)\ge\kappa-\eta`, then $`|v-u|>r/2`.
:::

:::proof "sharp_lens"
Suppose that $`|v-u|\le r/2`. If $`u` has real part $`c_1`, then
$`\operatorname{Re}(v)\le\kappa-2\eta` by {bpref "lens_tip"}[the bound on the tip]. Since $`r<R`, the
number $`\eta` is positive, and this contradicts the hypothesis. If $`u` has real part $`c_2`, the second
disk alone gives $`\operatorname{Re}(v)\le r/2+c_2`. It remains to see that this is less than
$`\kappa-\eta`. The difference
$`\kappa-\eta-r/2-c_2=\bigl(r^2-8r+15\varphi+1\bigr)/16=\bigl((r-4)^2+15(\varphi-1)\bigr)/16` is positive
for every $`r`.
:::

The straight step back from a center at $`\kappa-\eta` has its midpoint $`\tfrac12` farther left. Since
$`\kappa=(1+L)/2`, the line for centers becomes a line for midpoints:
$$`\kappa-\eta-\tfrac12=\tfrac L2-\eta.`
A stair whose midpoint is at least this far to the right or to the left has a dead end.

When the disks grow, $`\eta` shrinks, and the tip and the line come closer. The film ends where $`\eta`
is zero: at $`R=\sqrt{3+\varphi}` the tip is the point $`v_*` of the proof, on the line itself.

# Walls

%%%
tag := "levels"
number := false
-- Film 4.5, "The walk meets a wall" (notes/storyboards.md), the central film: `walk-meets-wall`.
%%%

Now put the two pictures together. Shade the middle of the turned window, as far as $`L/2-\eta` to each
side of its center. A stair with its midpoint outside this strip has a dead end. The strip has width
$`L-2\eta`, a little less than the spacing $`L` of the comb. So nearly every comb has a line in the
strip. Not every comb.

:::figure TDCSGFigures.FilmFigures.walkMeetsWall (label := "walk-meets-wall") (alt := "Above, a circular window with a vertical strip in its middle and evenly spaced vertical lines. Below, five shelves, the floors of one counter. On the floors 2, 1 and 0 a line falls in the strip. On floor minus 1 the lines miss it, and the shelf is a wall. A walker goes down to floor minus 1, finds no other way on, and comes back up.")
_The walk meets a wall._ Above, the window of the walk of {ref "centers-frames"}[Chapter 3], at $`r=2.13` and
$`x=0.93`, turned so that the arrow of the counter $`n_2` points to the right. The vertical lines are the
comb of one floor. The dark line in the inset is the last place at which a stair fits in the window.
Below, the floors of $`n_2`, with each center under its place in the window. A disk is a left center, a
square a right one.
:::

On floor $`-1` the line nearest to the strip is at $`-0.5566`. The strip ends at $`-0.5540`, and a stair
fits in the window as far out as $`0.5650`. So a stair can stand on this line, just
outside the strip, and the walk has one there.

:::definition "good_level" (lean := "TDCSG.Five.IsGoodLevel") (uses := "center_projection")
Fix the radius $`r`, the window center $`x` and a counter $`j`. Floor $`m` is a _wall_ when every line of
its comb is farther than $`L/2-\eta` from the window's center:
$$`\bigl|(1+\varphi/2)\,m+\tfrac12-\operatorname{Re}(x\zeta^{-j})+Lp\bigr|>\tfrac L2-\eta`
for every integer $`p`. In Lean a floor is a _level_ and a wall is a _good level_.
:::

A wall may still have a stair, just outside the strip. If it stands to the right, its right end is beyond
the line of the last section. That end is a right center, so it is a dead end. If the stair stands to the
left, the same holds for its left end, which is a left center.

:::lemma_ "terminal_crossing" (lean := "TDCSG.Five.IsGoodLevel.leaf") (uses := "good_level, active_graph, unit_step, sharp_lens, stair_places")
Let $`0\le r<R`, and let floor $`m` of counter $`j` be a wall. Let a stair join a left center $`n` on floor
$`m` to the right center $`n+e_j`, both in the window. Then one of its two ends has no other neighbor:
either no $`n+e_k` with $`k\ne j` lies in the window, or no $`n+e_j-e_k` with $`k\ne j` does.
:::

:::proof "terminal_crossing"
Turn the window: put $`q=(P(n)-x)\zeta^{-j}`, so that $`|q|\le r/2` and $`|q+1|\le r/2`. The midpoint of the
stair is at $`\operatorname{Re}(q)+\tfrac12`. By {bpref "stair_places"}[the lemma on the places of stairs]
it is on the comb of floor $`m`, and since the floor is a wall,
$`|\operatorname{Re}(q)+\tfrac12|>L/2-\eta`.

If $`\operatorname{Re}(q)+\tfrac12>L/2-\eta`, put $`v=q+1`, the turned position of $`n+e_j`. Its real part
exceeds $`\kappa-\eta`. For $`k\ne j` the label $`n+e_j-e_k` is at $`v-\zeta^{k-j}`, and $`\zeta^{k-j}` has
real part $`c_1` or $`c_2`. So {bpref "sharp_lens"}[the lens estimate] puts it outside the window.

Otherwise $`\operatorname{Re}(q)+\tfrac12<-(L/2-\eta)`. Put $`v=-q`, the reflection of $`n` in the window's
center. Its real part again exceeds $`\kappa-\eta`. For $`k\ne j` the label $`n+e_k` is at
$`-(v-\zeta^{k-j})`, and the same estimate puts it outside the window.
:::

So a walk can touch a wall but not pass it. The one exception is a walk that _starts_ at the dead end: it
passes the wall with its first step. The next chapter starts its walks well between two walls.

# Walls keep coming

%%%
tag := "recurrence"
number := false
-- Film 4.6, "Walls keep coming" (notes/storyboards.md): `walls-keep-coming`, with the figure
-- `level-phases` beside it.
%%%

One wall stops one counter in one direction, for one point. The proof needs walls above and below, for
all five counters, wherever the point is.

Roll the comb up, so that all its lines become one point on a circle of circumference $`L`. The strip
covers this circle except for a short arc of length $`2\eta`. A floor is a wall exactly when its point
falls in the arc. One floor up, the point moves on by $`0.618` of the circle.

:::figure TDCSGFigures.FilmFigures.wallsKeepComing (label := "walls-keep-coming") (alt := "The horizontal line through a window carries evenly spaced points and is rolled up on a circle, where they are one point. The strip covers the circle except for an arc at the top. Beside the circle the floors stand as a tower. From floor to floor the point turns by the same part of the circle, and the floors whose points are in the arc are walls.")
_Walls keep coming._ The counter $`n_0` at $`r=1.8`, for the point with $`x=0.87`. The line through the middle of
the window is rolled up on a circle that is one spacing around, and drawn larger. A floor is a wall exactly
when its mark is in the green arc. Which floors are walls is computed exactly; the pictures while the line
rolls up are an illustration. The last step shows two other points; its bound of $`8` floors is for $`r=1.8`.
Five floors move the mark by $`+0.090` of the circle, eight by $`-0.056`. The arc is $`0.154` long, more than
both together, so from any place in the arc one of the two moves stays in it: after each wall there is another
at most $`8` floors higher. _(Proved on paper.)_
:::

The amount $`\varphi-1` is irrational. So the points never repeat, and they come back to the arc again
and again. {figref "level-phases"}[] shows the floors $`-13` to $`9` all at once.

:::figure TDCSGFigures.Levels.levelPhases (label := "level-phases") (inline := true) (alt := "A plot of the phase of each floor m from minus 13 to 9, in units of L, between minus one half and one half. The floors minus 10, minus 2 and 3 land in the shaded bands of the walls next to plus and minus L over 2; dashed vertical lines mark lo = minus 10 and hi = 3, and a shaded column marks the gap |m| ≤ 2.")
The floors of {figref "walls-keep-coming"}[the film] in one picture. Each dot shows how far the nearest line of the comb is from the
window's center, in units of $`L`. The floors in the two bands (large dots) are walls. The proof of the
next chapter looks for a wall $`lo` on floor $`-3` or below and a wall $`hi` on floor $`3` or above, so
that the first step of a walk crosses neither. In the range drawn these are $`lo=-10` and $`hi=3`.
The wall $`-2` is in the gap between the two searches (shaded column) and is not used.
:::

How long is the wait for the next wall? The proof needs one bound that holds wherever the point is.
There is one, because finitely many turns already come close to every place. After enough
floors, the marks on the circle come within $`\eta` of every place. Start anywhere: that many floors
are enough. In general terms:

:::lemma_ "bounded_returns" (lean := "DenseRange.exists_natAbs_le_zsmul_add_mem, Irrational.exists_abs_le_lt_norm_zsmul_add")
Let $`G` be an additive group with a compact topology in which addition is continuous, and let
the integer multiples of $`g\in G` be dense. For each nonempty open set $`U` there is a bound
$`K` such that every $`y` has a translate $`ig+y\in U` with $`|i|\le K`. In particular, for
$`L>0`, $`\eta>0` and irrational $`\alpha/L`, every point of the
circle $`\mathbb R/L\mathbb Z` has a translate by $`i\alpha`, with $`|i|\le K`, at distance more
than $`L/2-\eta` from zero.
:::

:::proof "bounded_returns"
By density, the open sets $`-ig+U` with $`i\in\mathbb Z` cover the group. Compactness gives a
finite subcover, and $`K` is the largest $`|i|` that occurs. On the circle the multiples of
$`\alpha` are dense because $`\alpha/L` is irrational. The points at distance more than
$`L/2-\eta` from zero form an open set containing the half period.
:::

The same fact, said for floors instead of points of a circle:

:::lemma_ "irrational_levels" (lean := "TDCSG.Five.exists_abs_le_forall_lt_abs_add_mul") (uses := "bounded_returns")
For $`L>0`, $`\eta>0` and irrational $`\alpha/L` there is a bound $`K` with the following
property. For every real number $`\beta` and every integer $`m_0`, some floor $`m_0+i` with
$`|i|\le K` satisfies $`|\alpha(m_0+i)+\beta+Lp|>L/2-\eta` for every integer $`p`.
:::

:::proof "irrational_levels"
Apply {bpref "bounded_returns"}[the bounded return time] to the point $`m_0\alpha+\beta` of the circle.
The distance from $`\alpha(m_0+i)+\beta` to zero on the circle is at most
$`|\alpha(m_0+i)+\beta+Lp|` for every $`p`.
:::

The point $`x` and the choice of the counter only turn the circle to a new starting place. So one bound
serves them all.

:::theorem "all_walls" (lean := "TDCSG.Five.exists_isGoodLevel") (uses := "good_level, irrational_levels")
Let $`0\le r<R`. There is a bound $`K` such that, for every window center $`x`, every counter $`j` and
every integer $`m_0`, one of the floors $`m_0-K,\ldots,m_0+K` is a wall.
:::

:::proof "all_walls"
Take $`\alpha=1+\varphi/2`, $`L=\varphi-1/2` and $`\eta=(3+\varphi-r^2)/16`, which is positive
below $`R`. The ratio $`\alpha/L=\varphi` is irrational, so
{bpref "irrational_levels"}[the lemma on floors] applies. The number
$`\beta=1/2-\operatorname{Re}(x\zeta^{-j})` is the only place where $`x` and $`j` enter, and the
bound $`K` does not depend on it.
:::

# At the critical radius

%%%
tag := "no-walls"
number := false
-- Film 4.7, "No walls left" (notes/storyboards.md): `no-walls-left`.
%%%

Larger disks have a shorter arc and fewer walls. Take the counter $`n_2` of the walk that met a wall, at
$`x=0.93`, and its floors $`-13` to $`13`. At $`r=1.8` the walls are $`-9`, $`-1`, $`7` and $`12`. At $`r=2` and at
$`r=2.13` only $`-1` is left, and at $`r=2.141` none. There are still infinitely many, farther away: the nearest are
$`-234` and $`143`. _(Decided exactly.)_

:::figure TDCSGFigures.FilmFigures.noWallsLeft (label := "no-walls-left") (alt := "A circle with an arc at its top, and the floors of a counter as a tower. As the disks grow, the arc gets shorter, and the walls disappear one after the other. At the critical radius the arc is a point. The circle is unrolled to a line, on which the strip is as wide as the spacing of the points.")
_No walls left._ The counter $`n_2` of the walk that met a wall, on the same circle. The marks of the floors
stay, and only the radius grows. The round inset enlarges the top of the circle. The last two pictures are
drawn at a radius less than $`10^{-9}` below the critical one, and the circle unrolls as an illustration.
:::

At the critical radius the arc closes to a point. The strip is as wide as the spacing, and lines spaced
$`L` apart always leave one within $`L/2` of the center. No floor is a wall, and none is at any larger
radius. _(Proved in Lean.)_ The theorem is
`TDCSGExamples.not_isGoodLevel`.

Below the critical radius, then, every counter has walls above and below. The next chapter uses them to
close a box around the walk. At the critical radius this argument has nothing to hold on to, and
{ref "chord"}[the chapter on the chord] shows that it could not: there the point $`0` does have
infinitely many places.

# Side remarks

%%%
tag := "walls-remarks"
number := false
%%%

* *The other dead ends of the film's walk.* The walk of {figref "walk-meets-wall"}[] has six centers: one in
  the middle and five around it, and each of the five is a dead end. The film explains the one it
  reaches, $`e_0-e_2`, by a wall of $`n_2`. Its mirror image $`e_0-e_3` stands at a wall of $`n_3` in the same way.
  Nothing in this chapter forces the other three.
* *Walls without stairs.* For most radii no stair fits at a wall at all. Both ends of a stair lie in the
  window, so its midpoint is at most $`r/2-1/2` from the center; at a wall it is more than $`L/2-\eta`
  away. Both can hold only if $`r/2-1/2>L/2-\eta`, that is, $`r^2-8r+7\varphi+1<0`. For $`r<R` this means
  $`r>4-\sqrt{15-7\varphi}\approx2.083`. Below that radius the line $`\kappa-\eta` lies outside the
  window, or just touches it, and {bpref "sharp_lens"}[the lens estimate] speaks of no center inside it.
  Our example has $`r=2.13`. _(Proved on paper, here.)_
* *The estimate is sharp.* The bound $`\kappa-2\eta` on the tip is reached only at $`r=R`, where $`\eta=0` and
  the tip is $`v_*`: equality in the proof forces $`v=v_*`, and this point lies in the lens only when
  $`r\ge R`. _(Proved on paper, here.)_
* *A wall is a floor, not a line in the window.* The same place in the window can be passed on one floor and
  be a dead end on another.
* *How many floors are walls.* The arc is $`2\eta` out of $`L`. In the long run that is the share of walls,
  about one floor in $`6.5` at $`r=1.8` and one in $`110` at $`r=2.13`. _(Known: the multiples of an irrational
  number are evenly spread on the circle, a theorem of Bohl, Sierpiński and Weyl.)_
* *Names in Lean.* Floor $`m` of counter $`j` is a level `m` of the coordinate `j`; a wall is
  `TDCSG.Five.IsGoodLevel`. A dead end is a leaf of the graph `TDCSG.Five.centerGraph`.
