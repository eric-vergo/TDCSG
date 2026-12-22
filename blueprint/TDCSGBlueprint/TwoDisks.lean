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
larger than $`1` they overlap, and we call the overlap the _lens_. A point in the lens can be moved
by either disk. This is where all the difficulty comes from.

# Turning a disk

%%%
tag := "disks-turning"
number := false
%%%

Turn the left disk clockwise by a fifth of a full turn. Every point inside it, or on its rim, is
carried along. Every point outside it stays where it is. Call this move $`a`. The move $`b` does the
same with the right disk.

:::figure TDCSGFigures.generatorStep (label := "generator-step") (links := TDCSGFigures.generatorStep_spec) (alt := "Two overlapping closed disks of radius 1.5 centered at minus one and one, with their lens. The left disk turns 72 degrees clockwise about minus one, carrying the points inside it, the origin among them, while the points just outside it stay. Then the turn of the origin to a of zero is drawn as an arc.")
The move $`a` at radius $`1.5`. The point $`0` lies in both disks, so either move carries it. The
move $`a` turns it by $`72^\circ` about $`-1`, along the dashed arc, to $`a(0)=-1+\zeta^4`, where
$`\zeta=e^{2\pi i/5}`. The points just outside the left disk stay. The point $`a(0)` lies in the left
disk only.
:::

Nothing is special about fifths here. Choose a whole number $`n` and turn by $`360/n` degrees. We
call $`n` the _order_ of the turn: after $`n` turns everything is back. The two disks may have
different orders and different radii, and the definitions allow it, but in the main theorem both
turn by fifths and have the same radius.

The points of the plane are written as complex numbers. Then a clockwise turn by $`360/n` degrees
about $`c` multiplies $`z-c`, the arrow from the center to the point, by one fixed number,
$`\exp(-2\pi i/n)`. The length of this arrow, $`|z-c|`, is the distance of the point from the
center. A turn does not change it, so a point of the disk stays in the disk.

A _permutation_ of the plane is a rearrangement of its points: no two points land on the same place,
and no place is left empty. A move is one, because the disk as a whole turns onto itself.
The two moves $`a` and $`b` are called the _generators_: every other rearrangement will be made from
them.

:::definition "disk_rotation" (lean := "TDCSG.rotation, TDCSG.diskRotation, TDCSG.genA, TDCSG.genB, TDCSG.diskPerm, TDCSG.permA, TDCSG.permB")
For a center $`c`, order $`n` and radius $`r`, the disk rotation sends $`z` to
$`c+\exp(-2\pi i/n)(z-c)` if $`|z-c|\le r`, and fixes $`z` otherwise. It is a permutation of
the plane. The generators $`a` and $`b` are the disk rotations about $`-1` and $`1`.
:::

Undoing a move needs no new move. For $`n\ge1`, $`n` turns of one disk bring everything back, and
$`n-1` more turns undo one turn. For fifths, four more turns undo a turn.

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

Write a list of moves as a row of letters, and carry them out from left to right. Such a row is a
_word_. The word $`ab` means: first turn the left disk, then the right one. A letter does nothing to
a point that lies outside its disk at that moment.

:::figure TDCSGFigures.wordSteps (label := "word-steps") (alt := "Two overlapping disks of radius 2.1 about minus one and one. The origin is followed through the word a b b a: it turns 72 degrees clockwise about minus one, then twice about one, leaving faint marked points behind; at the last letter it lies outside the left disk, a dashed segment from minus one shows it, and it stays.")
The word $`abba` followed from the point $`0` at radius $`2.1`: $`z_0=0`, and $`z_k` is the point
after $`k` letters. A letter turns the point by $`72^\circ` clockwise about its center, circled, when
the point lies in that letter's closed disk, and leaves it otherwise. The letters $`a`, $`b`, $`b`
find the point in their disk. The last $`a` finds $`z_3` outside the left disk, farther than $`2.1`
from $`-1` (dashed), so $`z_4=z_3`.
:::

*An example to keep.* Take $`r=2.13` and the point $`0.86`, which lies in both disks. We shall meet
this point again in Chapters 3 and 4. Play the word $`bbabaaaabbb`.

* The letters $`b`, $`b` move the point a little: it is only $`0.14` away from the center $`1`.
* The next letter, $`a`, swings it far to the left, out of the right disk.
* Now $`b` does nothing.
* Four more letters $`a` bring the point back to where the first $`a` picked it up. Together they
  are five turns of the left disk.
* Three more letters $`b` complete five turns of the right disk, and the point is home.

The Lean kernel has checked this example by exact computation: the fourth letter is the only one
that does nothing, and the word brings the point back (`TDCSGFigures.Examples.short_idle`). The same
word moves other points. It carries $`0`, for instance, to a point near $`0.69+0.95i`. _(Numerical.)_

*The order matters.* At the same radius, start from $`0`. The word $`ab` takes it to
$`(1-\omega)^2`, about $`-0.43+1.31i`. Here $`\omega=\zeta^4=\exp(-2\pi i/5)` is the number that
turns by a fifth clockwise. The word $`ba` takes it to the opposite point $`-(1-\omega)^2`. To
check the first, note that $`a(0)=\omega-1` lies in the right disk, since its distance from $`1` is
$`|\omega-2|\approx1.94`; so $`b` moves it to $`1+\omega(\omega-2)=(1-\omega)^2`. The second
follows by turning the whole picture by half a turn about $`0`, which exchanges the two disks.

# The group, and the places of a point

%%%
tag := "disks-group"
number := false
-- Still place: storyboard figure "Finite and infinite groups", under the second paragraph:
-- the 25 places of the point 0.86 beside a chord that fills up.
%%%

A word rearranges the plane: it says for every point where that point ends up. Different words may
give the same rearrangement, as the empty word and $`aaaaa` do for fifths. Collect all
rearrangements that words give, each once. This collection is the _compound symmetry group_ of the
two disks. Two of its elements can be carried out one after the other, and each can be undone; that
is what the word “group” asks for.

Now follow one point $`z` only. The places that words can bring it to form its _orbit_. The point
$`0.86` at radius $`2.13` has 25 places. This count is an exact computation
(`TDCSGFigures.Examples.short_orbit`), and Chapter 3 explains how the places are found.

The exact definition uses two more words. The _restriction_ of a turn to a disk is the turn applied to
the points of the disk only. The _cyclic group_ generated by a turn is the collection of all its
repetitions, forward and backward; for fifths it has five elements.

:::definition "group_orbit" (lean := "TDCSG.rotationIsometry, TDCSG.ballRotation, TDCSG.GG, TDCSG.orbit") (uses := "disk_rotation, ball_restriction, compound_group")
The group $`GG_{n_1,n_2}(r_1,r_2)` is the compound symmetry group of two closed disks in
$`\mathbb C`: the disk of radius $`r_1` about $`-1`, carrying the cyclic group generated by the
restriction of the rotation of the plane through $`-2\pi/n_1` about $`-1`, and the disk of radius
$`r_2` about $`1`, carrying the cyclic group generated by the restriction of the rotation through
$`-2\pi/n_2` about $`1`. Write $`GG_n(r)=GG_{n,n}(r,r)`. The orbit of $`z` is the set of images
$`g(z)` for $`g` in the group.
:::

The definition builds the group from the two disks and their turns, because that is the form in
which it extends to many disks and to other spaces; the appendix
{ref "compound-symmetry"}[Compound symmetry in general] does this. The next statement says that it
is the collection of all words, as above. A group is _generated_ by some of its elements when these
and their inverses, the moves that undo them, already make everything in it by words. It is
_finitely generated_ when finitely many elements are enough.

:::lemma_ "generated_by_two" (lean := "TDCSG.GG_eq_closure, TDCSG.instFGSubtypePermComplexMemSubgroupGG, TDCSG.mulAction_orbit_eq") (uses := "group_orbit, compound_generators, ball_extension_facts")
The group $`GG_{n_1,n_2}(r_1,r_2)` is the group of permutations of the plane generated by $`a`
and $`b`. In particular it is finitely generated, and the orbit of $`z` consists of the images of
$`z` under all finite words in $`a`, $`b` and their inverses.
:::

*Reason.* All turns of one disk are repetitions of a single one, so the letters $`a` and $`b`, and
the moves that undo them, already make everything.

:::proof "generated_by_two" (lean := "TDCSG.ballPerm_ballRotation")
Each disk carries the cyclic group of one rotation, so by the generator lemma of the appendix,
{bpref "compound_generators"}[], the group is generated by the two extensions. The extension of the
restricted rotation of a disk is the disk rotation: on the disk both act as the rotation, and off the
disk both are the identity. So the group is generated by $`a` and $`b`. The elements of the group
generated by $`a` and $`b` are the finite products of $`a`, $`b` and their inverses, which gives the
description of the orbit. When $`n_1,n_2\ge1`, we have $`a^{-1}=a^{n_1-1}` and
$`b^{-1}=b^{n_2-1}`, so words in $`a` and $`b` alone suffice.
:::

:::lemma_ "two_disk_support" (lean := "TDCSG.diskUnion, TDCSG.ballUnion_eq_diskUnion, TDCSG.apply_eq_of_notMem_diskUnion, TDCSG.apply_mem_diskUnion") (uses := "group_orbit, compound_support")
Every element of $`GG_{n_1,n_2}(r_1,r_2)` fixes each point outside the union of the two disks and
maps that union into itself.
:::

*Reason.* A point outside both disks is never picked up, and a turn carries a point of a disk to a
point of the same disk.

:::proof "two_disk_support"
The union of the two disks is the union of the balls of the compound symmetry group, so this is
the support lemma of the appendix, {bpref "compound_support"}[].
:::

# When is the group finite?

%%%
tag := "disks-finite"
number := false
%%%

Two questions look alike. Does each point have finitely many places? Is the whole group finite? If
some point has infinitely many places, the group is infinite, because one rearrangement
brings the point to one place only.

:::lemma_ "infinite_of_orbit" (lean := "TDCSG.infinite_GG_of_infinite_orbit") (uses := "group_orbit")
If a point $`p` has an infinite orbit, the group is infinite.
:::

:::proof "infinite_of_orbit"
The orbit of $`p` is the image of the group under $`g\mapsto g(p)`. The image of a finite
group is finite.
:::

The other direction needs care. Suppose every point has finitely many places. There are infinitely
many points, and their numbers of places might grow without end. If one number bounds them all, the
group is finite. This is the form in which the finite half of the main theorem is proved.

:::lemma_ "two_disk_finite" (lean := "TDCSG.finite_of_encard_orbit_le") (uses := "generated_by_two, uniform_orbits")
If every orbit of $`GG_{n_1,n_2}(r_1,r_2)` has at most $`N` points, for one natural number
$`N`, the group is finite.
:::

*Reason.* On an orbit with at most $`N` places, the letter $`a` acts in one of finitely many ways,
and so does $`b`. Once we know how the two letters act on an orbit, we know how every word acts on
it. So there are finitely many possible patterns, and a word is known completely when we know what
it does in each pattern.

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

For two equal disks that turn by the same fraction the caution turns out to be unnecessary: if every
point has finitely many places, the group is finite. This is harder. It is proved in Lean
(`TDCSG.infinite_GG_iff_exists_infinite_orbit`) and appears here as
{bpref "matching_order_attainment"}[].

*Small disks.* When the disks do not meet, the two moves have nothing to do with each other. The
result then depends only on how often each disk was turned. Write $`C_n` for the group of the $`n`
turns of one disk, and $`C_{n_1}\times C_{n_2}` for the group that records one turn of each disk.
Two groups are _isomorphic_ when they are the same up to the names of their elements.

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

Let the disks grow. A larger disk can do whatever a smaller one did, so points only gain places.
Suppose the group of the larger disks is finite, with $`N` elements. Then no point has more than
$`N` places there, so none has more than $`N` with the smaller disks, and by
{bpref "two_disk_finite"}[] the smaller group is finite too. So once the group is infinite, it stays
infinite as the disks grow ({bpref "radius_monotonicity"}[]). If it is ever infinite, the radii split
into two ranges, finite first, then infinite, and the critical radius is where they meet.

The _infimum_ of a set of numbers is its greatest lower bound: the largest number that lies above
none of them. For the radii with an infinite group it is the number where they begin.

:::definition "critical_radius_def" (lean := "TDCSG.infiniteRadii, TDCSG.criticalRadius") (uses := "group_orbit")
The critical radius of order $`n` is the infimum of the radii $`r` at which $`GG_n(r)` is
infinite. When the group is finite at every radius, the set of these radii is empty, and the
critical radius is $`0` by Lean's convention for the infimum of the empty set of real numbers,
where a mathematician would expect $`+\infty`. By {bpref "crystallographic"}[] this is the case
for $`n=1,2,3,4,6`.
:::

Below the critical radius the group is finite, and above it the group is infinite, whenever it is
infinite at some radius (`TDCSG.finite_GG_of_lt_criticalRadius`,
`TDCSG.infinite_GG_of_criticalRadius_lt`). The definition alone does not say what happens at the
critical radius itself. There the group is infinite too, for every order at which it is infinite at
some radius ({bpref "matching_order_attainment"}[]).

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

From here to the end of Chapter 5 both disks turn by fifths, so $`n=5`. Let $`\varphi=(1+\sqrt5)/2`
be the golden ratio, and let $`R=\sqrt{3+\varphi}\approx2.149`. The theorem is sharp: it decides
finiteness at every radius, the critical radius $`R` included.

:::theorem "critical_radius_five" (lean := "TDCSG.CriticalRadius.finite_GG_five_iff, TDCSG.CriticalRadius.criticalRadius_five") (uses := "group_orbit, critical_radius_def")
For every real number $`r`, the group $`GG_5(r)` is finite if and only if $`r<\sqrt{3+\varphi}`.
Consequently the critical radius of order five is exactly $`\sqrt{3+\varphi}`, and the group is
infinite at the critical radius itself.
:::

The two halves are proved independently. That the group is infinite for $`r\ge R` is
{ref "chord"}[Chapter 2]. That it is finite for $`r<R` takes Chapters 3 to 5, and
{ref "boxed-in"}[Chapter 5] joins the halves. The radii $`1.5`, $`2.1` and $`2.13` of the examples
above lie below $`R`, so the groups in them are finite.

# Side remarks

%%%
tag := "disks-remarks"
number := false
%%%

*Order zero.* For $`n=0` Lean divides by zero with the convention $`2\pi i/0=0`, so the rotation
factor is $`\exp 0=1` and the disk rotation is the identity. This makes the definition total in
$`n`; the statements that need a genuine rotation assume $`n\ne0`.

*The group and its orbits in Lean.* The two centers and the two radii are written
`![leftCenter, rightCenter]` and `![r₁, r₂]`, functions on the two-element index type `Fin 2`, and
`GG n₁ n₂ r₁ r₂ : Subgroup (Perm ℂ)`. The orbit `TDCSG.orbit n₁ n₂ r₁ r₂ z` is the set
`{y | ∃ g ∈ GG n₁ n₂ r₁ r₂, g z = y}`, the same set as Mathlib's `MulAction.orbit`, which the
appendix uses.

*Other Lean objects in this chapter.* The plane is the type `ℂ` of complex numbers
([`Complex`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Basic/Complex/Basic.html#Complex)),
with distance $`d(z,w)=|z-w|`. The rotation factors are values of the complex exponential
[`Complex.exp`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Exponential.html#Complex.exp).
The square root
[`Real.sqrt`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Sqrt.html#Real.sqrt),
written `√x`, is defined on all real numbers and is $`0` for $`x\le0`. The golden ratio
$`\varphi=(1+\sqrt5)/2` is
[`Real.goldenRatio`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Real/GoldenRatio.html#Real.goldenRatio),
written `φ`. The infimum of a set of real numbers is `sInf`
([`InfSet.sInf`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Bounds/Defs.html#InfSet.sInf));
on the real numbers it is the usual infimum of a nonempty set bounded below, and Lean gives it the
value $`0` on the empty set
([`Real.sInf_empty`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Archimedean/Real/Basic.html#Real.sInf_empty)).
`Finite G` and `Infinite G` say that a group, or any type, `G` has finitely or
infinitely many elements. For a set `S`, such as an orbit, the statement that `S` has infinitely
many elements is
[`S.Infinite`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Basic/Finite/Defs.html#Set.Infinite).

*The figures.* In {figref "generator-step"}[] and {figref "word-steps"}[] the pictures at rest are
exact: `TDCSGFigures.generatorStep_spec` states what the last picture of the first shows,
`TDCSGFigures.generatorStep_keys` the drawn points and the turn, with $`a` applied to each of them,
and `TDCSGFigures.wordSteps_spec` the pictures of the second. Between two such pictures the browser
turns the drawn points about the center.
