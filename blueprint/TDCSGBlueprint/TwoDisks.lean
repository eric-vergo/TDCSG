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

#doc (Manual) "Two disks" =>

%%%
tag := "disks"
htmlSplit := .never
%%%

_You may turn either disk as often as you like. How much can you scramble?_

Draw two closed disks of the same radius $`r`, one centered at $`-1` and one at $`1`. When $`r` is
larger than $`1` they overlap in a _lens_. Either disk can move a point of the lens: all the
difficulty comes from there.

# Turning a disk

%%%
tag := "disks-turning"
number := false
%%%

Turn the left disk clockwise by a fifth of a full turn. Every point inside it or on its rim is
carried along; every other point stays. Call this move $`a`. The move $`b` does the same with the
right disk.

:::figure TDCSGFigures.generatorStep (label := "generator-step") (links := TDCSGFigures.generatorStep_spec) (alt := "Two overlapping closed disks of radius 1.5 centered at minus one and one, with their lens. The left disk turns 72 degrees clockwise, carrying the points inside it; the points just outside stay. An arc shows the turn of the origin to a of zero.")
The move $`a` at radius $`1.5`. The point $`0` turns by $`72^\circ` about $`-1`, along the
dashed arc, to $`a(0)=-1+\zeta^4`, where $`\zeta=e^{2\pi i/5}`.
:::

Instead of a fifth, turn by $`360/n` degrees, for a whole number $`n`; $`n` is the _order_ of the
turn. The two disks may have different orders and different radii.

We write the points of the plane as complex numbers. A clockwise turn by $`360/n` degrees about $`c`
multiplies the arrow $`z-c` from the center to the point by $`\exp(-2\pi i/n)`. Its length
$`|z-c|` stays the same, so a point of the disk stays in the disk.

A _permutation_ of the plane is a rearrangement of its points: no two points land on the same place,
and no place is left empty. A move is one, because the disk turns onto itself. The moves $`a` and
$`b` are called the _generators_, because every other rearrangement will be made from them.

:::definition "disk_rotation" (lean := "TDCSG.rotation, TDCSG.diskRotation, TDCSG.genA, TDCSG.genB, TDCSG.diskPerm, TDCSG.permA, TDCSG.permB")
For a center $`c`, order $`n` and radius $`r`, the disk rotation sends $`z` to
$`c+\exp(-2\pi i/n)(z-c)` if $`|z-c|\le r`, and fixes $`z` otherwise. It is a permutation of
the plane. The generators $`a` and $`b` are the disk rotations about $`-1` and $`1`.
:::

Undoing a move needs no new move: after one turn by a fifth, four more bring everything back.

# Words

%%%
tag := "disks-words"
number := false
-- Film place: storyboard film "Building a move, one turn at a time" (central film of the chapter).
-- It stands under the first paragraph, in the place of the figures "generator-step" and "word-steps":
-- the point 0.86 at radius 2.13 and the word bbabaaaabbb.
-- Film place: storyboard film "Order matters", under the paragraph "The order matters":
-- the words ab and ba on the point 0, in two panels.
%%%

A list of moves, written as a row of letters and carried out from left to right, is a _word_: $`ab`
means first the left disk, then the right one. A letter does nothing to a point outside its disk at
that moment.

:::figure TDCSGFigures.wordSteps (label := "word-steps") (alt := "Two overlapping disks of radius 2.1 about minus one and one. The origin follows the word a b b a: it turns once about minus one, then twice about one, leaving faint marks; at the last letter it lies outside the left disk, as a dashed segment shows, and stays.")
The word $`abba` followed from the point $`0` at radius $`2.1`: $`z_k` is its place after
$`k` letters. Each letter turns about its center, circled. The last $`a` finds $`z_3` farther than
$`2.1` from $`-1` (dashed), outside the left disk, so $`z_4=z_3`.
:::

*An example to keep.* Take $`r=2.13` and the point $`0.86`, which lies in both disks. Play the word
$`bbabaaaabbb`.

* The letters $`b`, $`b` move the point a little: it is only $`0.14` away from the center $`1`.
* The letter $`a` swings it far to the left, out of the right disk.
* Now $`b` does nothing.
* Four more letters $`a` complete five turns of the left disk. The point is back where the first
  $`a` picked it up.
* Three more letters $`b` complete five turns of the right disk, and the point is home.

Lean has checked this by exact computation (`TDCSGFigures.Examples.short_idle`). The same word moves
other points: it carries $`0` to a point near $`0.69+0.95i`. _(Numerical.)_

*The order matters.* At the same radius, $`a` takes $`0` to $`\zeta^4-1`, where
$`\zeta=e^{2\pi i/5}` and multiplying by $`\zeta^4` turns a fifth clockwise. Its distance from $`1`
is $`|\zeta^4-2|\approx1.94`, less than $`2.13`, so $`b` takes it on to
$`1+\zeta^4(\zeta^4-2)=(1-\zeta^4)^2\approx-0.43+1.31i`. By symmetry $`ba` takes $`0` to the
opposite point.

# The group, and the places of a point

%%%
tag := "disks-group"
number := false
-- Still place: storyboard figure "Finite and infinite groups", under the second paragraph:
-- the 25 places of the point 0.86 beside a chord that fills up.
%%%

Different words may give the same rearrangement, as the empty word and $`aaaaa` do for fifths.
All rearrangements that words give, each counted once, form the _compound symmetry group_ of the two
disks. It is a “group” because any two can be carried out in turn, and each can be undone.

Follow one point $`z`. The places that words can bring it to form its _orbit_. The point
$`0.86` at radius $`2.13` has exactly 25 places (`TDCSGFigures.Examples.short_orbit`).

The _restriction_ of a turn to a disk is the turn applied to the points of the disk only.
The _cyclic group_ generated by a turn consists of all its repetitions, forward and backward; for fifths it has five elements.

:::definition "group_orbit" (lean := "TDCSG.rotationIsometry, TDCSG.ballRotation, TDCSG.GG, TDCSG.orbit") (uses := "disk_rotation, ball_restriction, compound_group")
The group $`GG_{n_1,n_2}(r_1,r_2)` is the compound symmetry group of two closed disks in
$`\mathbb C`: the disk of radius $`r_1` about $`-1`, carrying the cyclic group generated by the
restriction of the rotation of the plane through $`-2\pi/n_1` about $`-1`, and the disk of radius
$`r_2` about $`1`, carrying the cyclic group generated by the restriction of the rotation through
$`-2\pi/n_2` about $`1`. Write $`GG_n(r)=GG_{n,n}(r,r)`. The orbit of $`z` is the set of images
$`g(z)` for $`g` in the group.
:::

The appendix {ref "compound-symmetry"}[Compound symmetry in general] treats many disks and other
spaces. A group is _generated_ by some of its elements when words in these and their inverses, the
moves that undo them, make everything in it. It is _finitely generated_ when finitely many are enough.

All turns of one disk are repetitions of a single one. So two moves are enough for everything.

:::lemma_ "generated_by_two" (lean := "TDCSG.GG_eq_closure, TDCSG.instFGSubtypePermComplexMemSubgroupGG, TDCSG.mulAction_orbit_eq") (uses := "group_orbit, compound_generators, ball_extension_facts")
The group $`GG_{n_1,n_2}(r_1,r_2)` is the group of permutations of the plane generated by $`a`
and $`b`. In particular it is finitely generated, and the orbit of $`z` consists of the images of
$`z` under all finite words in $`a`, $`b` and their inverses.
:::

:::proof "generated_by_two" (lean := "TDCSG.ballPerm_ballRotation")
Each disk carries the cyclic group of one rotation, so by the generator lemma of the appendix,
{bpref "compound_generators"}[], the group is generated by the two extensions. The extension of the
restricted rotation of a disk is the disk rotation: on the disk both act as the rotation, and off the
disk both are the identity. So the group is generated by $`a` and $`b`. The elements of the group
generated by $`a` and $`b` are the finite products of $`a`, $`b` and their inverses, which gives the
description of the orbit. When $`n_1,n_2\ge1`, we have $`a^{-1}=a^{n_1-1}` and
$`b^{-1}=b^{n_2-1}`, so words in $`a` and $`b` alone suffice.
:::

No turn picks up a point outside both disks, and each turn keeps its own disk in place.

:::lemma_ "two_disk_support" (lean := "TDCSG.diskUnion, TDCSG.ballUnion_eq_diskUnion, TDCSG.apply_eq_of_notMem_diskUnion, TDCSG.apply_mem_diskUnion") (uses := "group_orbit, compound_support")
Every element of $`GG_{n_1,n_2}(r_1,r_2)` fixes each point outside the union of the two disks and
maps that union into itself.
:::

:::proof "two_disk_support"
The union of the two disks is the union of the balls of the compound symmetry group, so this is
the support lemma of the appendix, {bpref "compound_support"}[].
:::

# When is the group finite?

%%%
tag := "disks-finite"
number := false
%%%

If the group is finite, every point has finitely many places, because a rearrangement brings a point
to one place only.

:::lemma_ "infinite_of_orbit" (lean := "TDCSG.infinite_GG_of_infinite_orbit") (uses := "group_orbit")
If a point $`p` has an infinite orbit, the group is infinite.
:::

:::proof "infinite_of_orbit"
The orbit of $`p` is the image of the group under $`g\mapsto g(p)`. The image of a finite
group is finite.
:::

The converse needs care: even if every point has finitely many places, their numbers might grow
without end from point to point. The finite half of the main theorem therefore finds one number that
bounds them all.

On an orbit with at most $`N` places, $`a` and $`b` can act in only finitely many patterns.
A word is known completely when we know what it does in each pattern.

:::lemma_ "two_disk_finite" (lean := "TDCSG.finite_of_encard_orbit_le") (uses := "generated_by_two, uniform_orbits")
If every orbit of $`GG_{n_1,n_2}(r_1,r_2)` has at most $`N` points, for one natural number
$`N`, the group is finite.
:::

:::proof "two_disk_finite"
The group $`G` is finitely generated by {bpref "generated_by_two"}[]. It acts faithfully on the
plane, because its elements are permutations of the plane, and its orbits are uniformly bounded. So the
orbit-bound lemma of the appendix, {bpref "uniform_orbits"}[], applies.

Here is its argument for two disks. Let an orbit have $`m\le N` points and number them
$`1,\ldots,m`. The action of $`G` on the orbit becomes a homomorphism from $`G` to the group $`S_m`
of permutations of $`m` letters. A homomorphism is determined by the images of $`a` and $`b`, so
there are at most $`(m!)^2` of them for each $`m`, and finitely many in all. Send $`g\in G` to the
list of its images under all the homomorphisms that occur. This is a homomorphism from $`G` to a
finite group. If $`g` is sent to the identity, then $`g` fixes every point of every orbit, so $`g` is
the identity. Hence the homomorphism is injective, and $`G` is finite.
:::

For two equal disks of the same order no common bound is needed: if every point has finitely many
places, the group is finite. This is part of {bpref "matching_order_attainment"}[].

*Small disks.* When the disks do not meet, only the number of turns of each disk matters. Write
$`C_n` for the group of the $`n` turns of one disk, and $`C_{n_1}\times C_{n_2}` for the group that
records one turn of each. Groups are _isomorphic_ when they are the same up to the names of their
elements.

:::theorem "disjoint_disks" (lean := "TDCSG.nonempty_mulEquiv_of_add_lt_two, TDCSG.card_GG_of_add_lt_two, TDCSG.finite_GG_of_lt_one") (uses := "disk_rotation, group_orbit, generated_by_two, ball_extension_facts, compound_disjoint")
Let $`n_1,n_2\ne0` and $`0<r_1`, $`0<r_2` with $`r_1+r_2<2`. Then the two disks are disjoint
and $`GG_{n_1,n_2}(r_1,r_2)` is isomorphic to $`C_{n_1}\times C_{n_2}`, of order $`n_1n_2`.
Moreover, for every $`n`, the group $`GG_n(r)` is finite for every $`r<1`.
:::

For fifths and $`0<r<1` there are $`5\cdot5=25` rearrangements.

:::proof "disjoint_disks" (lean := "TDCSG.leftDisk_disjoint_rightDisk, TDCSG.orderOf_diskPerm, TDCSG.GG_eq_bot_of_eq_one, TDCSG.diskPerm_eq_one_of_nonpos")
The centers are at distance $`2>r_1+r_2`, so the disks are disjoint, and the product theorem of the
appendix, {bpref "compound_disjoint"}[], gives the product of the two cyclic groups. A disk rotation
of order $`n\ne0` and positive radius $`r` has order exactly $`n`: its $`n`th power is the identity,
and for $`0<m<n` its $`m`th power moves the point $`c+r` of the rim, because
$`\exp(-2\pi im/n)\ne1`. So the two cyclic groups have $`n_1` and $`n_2` elements.

For the second statement let $`r<1`. If $`r\le0`, each disk contains at most
its center, both generators are the identity, and the group is trivial. If $`n=0`, both generators
are the identity as well. Otherwise $`n\ne0` and $`0<r<1`, so the first statement with
$`r_1=r_2=r` gives a group of order $`n^2`.
:::

# The critical radius

%%%
tag := "disks-critical-radius"
number := false
%%%

Let the disks grow. Points only gain places: with the larger disks, leave out the letters that missed
the point before, and it makes the same journey. So if the larger disks have a finite group, with
$`N` elements, no point has more than $`N` places with the smaller disks, and by
{bpref "two_disk_finite"}[] their group is finite too ({bpref "radius_monotonicity"}[]). The critical
radius is the _infimum_ of the radii with an infinite group: the largest number that lies above none
of them.

:::definition "critical_radius_def" (lean := "TDCSG.infiniteRadii, TDCSG.criticalRadius") (uses := "group_orbit")
The critical radius of order $`n` is the infimum of the radii $`r` at which $`GG_n(r)` is
infinite. When the group is finite at every radius, the set of these radii is empty, and the
critical radius is $`0` by Lean's convention for the infimum of the empty set of real numbers,
where a mathematician would expect $`+\infty`. By {bpref "crystallographic"}[] this is the case
for $`n=1,2,3,4,6`.
:::

If the group is infinite at some radius, it is finite below the critical radius and infinite above it.
At the critical radius it is infinite too, by {bpref "matching_order_attainment"}[].

:::lemma_ "critical_radius_of_iff" (lean := "TDCSG.criticalRadius_eq_of_forall_finite_iff") (uses := "critical_radius_def")
If $`GG_n(r)` is finite exactly for $`r<r_0`, then the critical radius of order $`n` is $`r_0`.
:::

:::proof "critical_radius_of_iff"
The radii with an infinite group are then the closed half-line $`[r_0,\infty)`, whose infimum
is $`r_0`.
:::

# The main theorem

%%%
tag := "disks-main-theorem"
number := false
%%%

From here to the end of Chapter 5 both disks turn by fifths. Let $`\varphi=(1+\sqrt5)/2` be the golden
ratio and $`R=\sqrt{3+\varphi}\approx2.149`.

:::theorem "critical_radius_five" (lean := "TDCSG.CriticalRadius.finite_GG_five_iff, TDCSG.CriticalRadius.criticalRadius_five") (uses := "group_orbit, critical_radius_def")
For every real number $`r`, the group $`GG_5(r)` is finite if and only if $`r<\sqrt{3+\varphi}`.
Consequently the critical radius of order five is exactly $`\sqrt{3+\varphi}`, and the group is
infinite at the critical radius itself.
:::

{ref "chord"}[Chapter 2] proves that the group is infinite for $`r\ge R`. Chapters 3 to
{ref "boxed-in"}[5] prove that it is finite for $`r<R`. All the examples above have
$`r<R`, so their groups are finite.

# Side remarks

%%%
tag := "disks-remarks"
number := false
%%%

*In Lean.* The group is `GG n₁ n₂ r₁ r₂ : Subgroup (Perm ℂ)`, and the orbit
`TDCSG.orbit n₁ n₂ r₁ r₂ z` is the set `{y | ∃ g ∈ GG n₁ n₂ r₁ r₂, g z = y}`. For $`n=0` the
disk rotation is the identity, because Lean puts $`2\pi i/0=0`. The two sides of
the critical radius are `TDCSG.finite_GG_of_lt_criticalRadius` and
`TDCSG.infinite_GG_of_criticalRadius_lt`. More is in the
{ref "reading-lean"}[guide to the Lean].

*The figures.* The pictures at rest are exact (`TDCSGFigures.generatorStep_spec`,
`TDCSGFigures.generatorStep_keys`, `TDCSGFigures.wordSteps_spec`); the turns between them are drawn by
the browser.
