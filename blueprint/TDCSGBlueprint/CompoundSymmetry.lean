/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude, Claude Opus 5.6
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigures
import TDCSG.CriticalRadius.Five

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Appendix: Compound symmetry in general" =>

%%%
tag := "compound-symmetry"
file := "Compound-symmetry"
htmlSplit := .never
%%%

_What is left of two turning disks when the plane, the disks and the turns are all replaced by
something more general?_

Quite a lot. Take any space in which distances make sense, any family of balls in it, and for each
ball any collection of its symmetries. Each symmetry moves the points of its own ball and leaves
the rest of the space alone. All the rearrangements that such moves produce together form a
_compound symmetry group_. The two disks of this site are the case of two balls in the plane.

The main line of the blueprint can be read by taking the facts below on trust. Every numbered statement
here is proved in Lean; the {ref "reading-lean"}[guide to the Lean] explains the notation.

# The words

%%%
tag := "compound-words"
number := false
%%%

Throughout, $`X` is a _pseudometric space_: a set with a distance function $`d(x,y)\ge0` that is
symmetric, with $`d(x,x)=0` and the triangle inequality. Two different points may be at
distance zero. Every metric space, the plane included, is one.

* A _permutation_ of $`X` is a map $`X\to X` that hits every point exactly once. Permutations can be
  performed one after the other and undone, so they form a _group_. The product $`gh` means: first
  $`h`, then $`g`. (The words of Chapter 1 are read the other way, from left to right.)
* A _subgroup_ is a part of a group that contains the identity, the product of any two of its
  elements, and the inverse of each.
* The group _generated_ by some permutations consists of everything that can be made from them
  and their inverses in finitely many steps. It is the smallest subgroup that contains them.
* A _cyclic_ group consists of the powers of one element, forward and backward. The turns of a disk
  by multiples of a fifth form one, with five elements.
* A _homomorphism_ is a map between groups that respects products: the image of $`gh` is the image of
  $`g` times the image of $`h`.
* An _isometry_ of a space onto itself is a permutation that preserves all distances.
* The _orbit_ of a point $`x` under a group $`G` is the set of its places $`g(x)`, for $`g` in
  $`G`.
* The _closed ball_ of radius $`r` about $`c` is the set of points $`x` with $`d(x,c)\le r`, the
  rim included.

Fix an index set $`\iota`, and for each $`i\in\iota` a center $`c_i\in X` and a radius
$`r_i\in\mathbb R`. Write $`B_i` for the closed ball of radius $`r_i` about $`c_i`. For each $`i`
choose a group $`H_i` of isometries of $`B_i` onto itself.

The Lean statements on this page use the same letters, most of them without declaring them: `X` is
the space, `ι` the index set, and `c`, `r` and `H` are the functions that send `i` to $`c_i`, $`r_i`
and $`H_i`. In the statements about one ball, `c` and `r` are its center and its radius.

# Turning one ball

%%%
tag := "compound-one-ball"
number := false
-- Film `extensionJump` (notes/storyboards.md, Appendices): a point crosses the rim and its image
-- jumps. It takes the place of the figure "extension-jump".
%%%

A symmetry of one ball says nothing about the points outside. To make it act on the whole space,
leave those points where they are.

:::definition "ball_extension" (lean := "IsometryEquiv.toPerm, TDCSG.ballPerm")
Let $`B` be the closed ball of radius $`r` about $`c` in $`X`. An isometry $`h` of $`B` onto
itself extends to the permutation $`\hat h` of $`X` that agrees with $`h` on $`B` and fixes every
point outside $`B`. The extension $`h\mapsto\hat h` is a group homomorphism from the isometry group
of $`B` to the permutations of $`X`.
:::

Nothing is lost in extending: different symmetries of the ball give different permutations
of the space.

:::lemma_ "ball_extension_facts" (lean := "TDCSG.ballPerm_apply_of_mem, TDCSG.ballPerm_apply_of_notMem, TDCSG.ballPerm_injective, TDCSG.ballPerm_eq_one_of_neg") (uses := "ball_extension")
The extension $`\hat h` acts on $`B` as $`h` and fixes every point outside $`B`. The extension
homomorphism is injective. If $`r<0`, then $`\hat h` is the identity.
:::

:::proof "ball_extension_facts" (lean := "IsometryEquiv.toPerm_injective")
The first two statements are the defining property of the extension by the identity. An isometry
of $`B` is determined by its underlying map, and a permutation of $`B` is recovered from its
extension by restricting to $`B`, so both maps in the composite are injective. For $`r<0` the
ball is empty, so every point lies outside it and is fixed.
:::

Many symmetries of a ball come from the space around it.

:::definition "ball_restriction" (lean := "TDCSG.ballRestrict")
Let $`e` be an isometry of $`X` onto itself with $`e(c)=c`. Its restriction to the closed ball
of radius $`r` about $`c` is an isometry of the ball onto itself, because
$`d(e(x),c)=d(e(x),e(c))=d(x,c)`.
:::

A turned disk tears the plane along its
rim, so the extension is not even continuous. The only common home for the extensions of all
the balls is the group of all permutations of $`X`.

:::figure TDCSGFigures.extensionJump (label := "extension-jump") (alt := "A closed disk B of radius 10 about c and a bar from 8 to 12 across its boundary circle, with p = 9 inside and q = 11 outside. The disk turns 72 degrees clockwise: the part of the bar inside B, with p, swings away; the part outside, with q, stays. Then the turn is drawn as an arc from p to its image, about 11.9 from q.")
A closed disk $`B` of radius 10 about $`c=0`, turned clockwise through $`72^\circ` and extended by
the identity. The bar from 8 to 12 is torn at the rim: the part in $`B`, with $`p=9`, turns, and the
part outside, with $`q=11`, stays. With $`\zeta=e^{2\pi i/5}` the image is $`\hat h(p)=9\zeta^4`.
Before the turn $`p` and $`q` are 2 apart; afterwards they are $`\sqrt{301-99\varphi}\approx11.9`
apart, where $`\varphi=(1+\sqrt5)/2`. However close to the rim they are taken, a jump stays.
:::

# All the balls together

%%%
tag := "compound-all-balls"
number := false
%%%

Now turn the balls one at a time, in any order.

:::definition "compound_group" (lean := "TDCSG.ballUnion, TDCSG.compoundSymmetryGroup") (uses := "ball_extension")
The compound symmetry group of the balls $`B_i` with the isometry groups $`H_i` is the subgroup
of the permutations of $`X` generated by the extensions $`\hat h` of all $`h\in H_i`, for all
$`i\in\iota`. The union of the balls is $`U=\bigcup_i B_i`.
:::

The radii are arbitrary real numbers. A ball of negative radius is empty and contributes only the
identity. With no balls, $`\iota` empty, the group is trivial.

In practice one names a few symmetries of each ball, such as one turn of each disk. If they
generate $`H_i` for each ball, their extensions generate the whole compound symmetry group.

:::lemma_ "compound_generators" (lean := "TDCSG.compoundSymmetryGroup_le_iff, TDCSG.compoundSymmetryGroup_eq_closure_of_eq_closure, TDCSG.compoundSymmetryGroup_zpowers") (uses := "compound_group")
A subgroup $`K` of the permutations of $`X` contains the compound symmetry group if and only if
it contains $`\hat h` for every $`h\in H_i` and every $`i`. If each $`H_i` is generated by a set
$`S_i`, the compound symmetry group is generated by the extensions of the elements of all the
$`S_i`. If each $`H_i` is the cyclic group generated by $`h_i`, it is generated by the
extensions $`\hat h_i`.
:::

:::proof "compound_generators"
The group generated by the image subgroups is contained in $`K` exactly when each image is. The
image of a generated subgroup under a homomorphism is generated by the image of the generating set
([`MonoidHom.map_closure`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Subgroup/Map.html#MonoidHom.map_closure)),
and the group generated by several generated subgroups is generated by the union of the generating
sets. The cyclic case, in which $`H_i` consists of the powers of $`h_i`, takes $`S_i=\{h_i\}`.
:::

# Where points can go

%%%
tag := "compound-support"
number := false
%%%

A point outside every ball is never touched, and a point inside can never be thrown out: if it
arrived outside, undoing the moves could not bring it back.

:::lemma_ "compound_support" (lean := "TDCSG.apply_eq_of_notMem_ballUnion, TDCSG.apply_mem_ballUnion_iff, TDCSG.image_ballUnion") (uses := "compound_generators, ball_extension_facts")
Every element $`g` of the compound symmetry group fixes each point outside $`U`, and maps $`U`
onto itself.
:::

:::proof "compound_support" (lean := "TDCSG.compoundSymmetryGroup_le_fixingSubgroup")
The permutations that fix every point outside $`U` form a subgroup. It contains every generator
$`\hat h`, which fixes every point outside its own ball, so it contains the whole group. If $`x\in
U` but $`g(x)\notin U`, then $`g` fixes $`g(x)`, so $`g(g(x))=g(x)`, and injectivity gives
$`g(x)=x\in U`, a contradiction. So $`g` maps $`U` into $`U`. The same holds for $`g^{-1}`, so
every $`y\in U` is the image of the point $`g^{-1}(y)\in U`, and $`g` maps $`U` onto $`U`.
:::

So a point keeps all its places in the union, or never moves.

:::lemma_ "compound_orbits" (lean := "TDCSG.orbit_subset_insert_ballUnion, TDCSG.orbit_eq_singleton_of_notMem_ballUnion") (uses := "compound_support")
The orbit of a point $`x` under the compound symmetry group lies in $`U\cup\{x\}`. If
$`x\notin U`, the orbit is $`\{x\}`.
:::

:::proof "compound_orbits"
If $`x\in U`, every $`g(x)` lies in $`U`. If $`x\notin U`, every $`g(x)` equals $`x`.
:::

# Balls that do not meet

%%%
tag := "compound-disjoint-balls"
number := false
-- Film `disjointDisks` (notes/storyboards.md, Appendices): the 25 positions of a pair of points, one
-- in each disk, as a table of five by five that fills one cell at a time. It takes the place of the
-- figure "disjoint-disks".
%%%

When no two balls share a point, a rearrangement is one independent choice of symmetry for each
ball. The group of all such choices is the _product_ $`\prod_i H_i`; _isomorphic_ means that two
groups are the same up to the names of their elements.

:::theorem "compound_disjoint" (lean := "TDCSG.mulEquivPi, TDCSG.nonempty_mulEquiv_pi, TDCSG.natCard_compoundSymmetryGroup") (uses := "compound_group, ball_extension_facts")
Suppose $`\iota` is finite and the balls $`B_i` are pairwise disjoint. Then the compound symmetry
group is isomorphic to the product $`\prod_i H_i`; the inverse isomorphism sends a family
$`(h_i)` to the product of the extensions $`\hat h_i`. In particular its order is
$`\prod_i |H_i|`, with the convention of `Nat.card` that an infinite group has order $`0`.
:::

:::proof "compound_disjoint" (lean := "TDCSG.commute_ballPerm, TDCSG.iSupIndep_map_ballPerm, TDCSG.piToCompoundSymmetryGroup")
Extensions from two disjoint balls move disjoint sets of points, so they commute. Hence sending
$`(h_i)` to the product of the $`\hat h_i`, whose order does not matter, is a homomorphism from
$`\prod_i H_i` to the permutations of $`X`. Its image contains the extension of every element of
every $`H_i` and is contained in the group they generate, so it is the compound symmetry group.
The homomorphism is injective: on $`B_i` the product acts as $`\hat h_i`, because the other factors
fix $`B_i` pointwise. So if the product is the identity, every $`\hat h_i` is the identity, and
then every $`h_i` is trivial by injectivity of the extension.
:::

Take two disjoint disks, each turned by fifths. Each has five positions, so the group has
$`5\cdot5=25` elements, and a pair of points, one in each disk and neither at a center, has 25
positions.

:::figure TDCSGFigures.disjointDisks (label := "disjoint-disks") (alt := "Two small copies of two disjoint closed disks, of radius 4/5 about minus one and 7/10 about one, each with a point in each disk. In the left copy the left point turns 72 degrees clockwise about minus one, then the right point about one; in the right copy the same two turns happen in the other order. Both copies end in the same picture, which gives way to the full-size figure with the arcs of the two turns.")
Two disjoint closed disks, $`B_1` of radius $`4/5` about $`-1` and $`B_2` of radius $`7/10` about
$`1`. Both turns are clockwise through $`72^\circ`. The turn $`a` moves the point $`x` of $`B_1` to
$`a(x)` and fixes the point $`y` of $`B_2`; the turn $`b` moves $`y` to $`b(y)` and fixes $`x`. On
the left $`a` comes first, on the right $`b`. Both orders end in the same picture: the turns commute. They generate
$`C_5\times C_5`, the product of two cyclic groups of order five.
:::

When balls overlap, the choices are no longer independent, and the group can be infinite even for
two disks and two turns, as the {bpref "critical_radius_five"}[main theorem] shows.

# When the group is finite

%%%
tag := "compound-finiteness"
number := false
%%%

It is easier to count the places of one point than the elements of a group. If every point has at
most $`N` places, a move only ever shuffles sets of at most $`N` points. With finitely many
generators there are finitely many ways to do that, so the group is finite.

A group of permutations acts _faithfully_: an element that fixes every point is the identity. A
group is _finitely generated_ if finitely many of its elements generate it.

:::lemma_ "uniform_orbits" (lean := "MulAction.finite_of_encard_orbit_le")
A finitely generated group acting faithfully on a set is finite if the sizes of all point
orbits share one finite bound.
:::

:::proof "uniform_orbits" (lean := "MonoidHom.finite_of_fg")
Let every orbit have at most $`N` points. Number the points of an orbit $`O` as $`1,\ldots,|O|`.
The action on $`O` is then a homomorphism from the group to the symmetric group on $`|O|` letters,
and it is determined by the images of the finitely many generators. Since $`|O|\le N`, there are
only finitely many such homomorphisms in all. Map the group to the product of the symmetric
groups indexed by the homomorphisms that occur, a finite group. An element of the kernel acts
trivially on every orbit, so it fixes every point, and it is the identity by faithfulness. The
group therefore embeds in a finite group.
:::

One bound must serve all the points. Finite orbits whose sizes grow without limit are not enough
for this argument.

:::theorem "compound_finite" (lean := "TDCSG.instFGSubtypePermMemSubgroupCompoundSymmetryGroupOfFiniteOfIsometryEquivElemClosedBall, TDCSG.finite_compoundSymmetryGroup_of_encard_orbit_le") (uses := "compound_generators, uniform_orbits")
If $`\iota` is finite and every $`H_i` is finitely generated, the compound symmetry group is
finitely generated. A finitely generated compound symmetry group whose orbits all have at most
$`N` points, for one natural number $`N`, is finite.
:::

:::proof "compound_finite"
The extensions of finite generating sets of the finitely many $`H_i` form a finite generating set,
by {bpref "compound_generators"}[]. A group of permutations of $`X` acts faithfully on $`X`, so
the bound on the orbits gives finiteness by {bpref "uniform_orbits"}[].
:::

# Comparing two groups

%%%
tag := "compound-comparison"
number := false
%%%

What happens when a ball grows? A turn of the small disk does to each point either what the turn of
the large disk does, or nothing. So every place that a point can reach with the small disks it
can also reach with the large ones. In the lemma, $`G'` is the group of the large disks, or any other
group that can imitate each move on its ball. If $`G'` is finite, so is every finitely
generated group with orbits inside those of $`G'`.

:::lemma_ "compound_monotone" (lean := "TDCSG.orbit_subset_orbit_of_eqOn, TDCSG.finite_of_forall_orbit_subset") (uses := "compound_generators, ball_extension_facts, uniform_orbits")
Let $`G'` be a group of permutations of $`X`. Suppose each $`H_i` is generated by a set $`S_i`,
and for every $`s\in S_i` the extension $`\hat s` agrees on $`B_i` with some element of $`G'`.
Then every orbit of the compound symmetry group lies in the orbit of $`G'` of the same point.
Moreover, for any two groups $`G` and $`G'` of permutations of $`X`, with $`G` finitely
generated and $`G'` finite, if every orbit of $`G` lies in the orbit of $`G'` of the same point,
then $`G` is finite.
:::

:::proof "compound_monotone" (lean := "TDCSG.encard_orbit_le_natCard")
Let $`O` be the $`G'`-orbit of $`x`, let $`s\in S_i`, and let $`g\in G'` agree with $`\hat s` on
$`B_i`. Then $`\hat s` maps $`O` into $`O`: a point $`y\in O` in $`B_i` goes to $`g(y)\in O`, and
a point of $`O` outside $`B_i` stays. So does $`\hat s^{-1}`: for $`y\in O` in $`B_i` the point
$`w=\hat s^{-1}(y)` lies in $`B_i`, so $`g(w)=\hat s(w)=y` and $`w=g^{-1}(y)\in O`; outside $`B_i`
nothing moves. By {bpref "compound_generators"}[] the $`\hat s` generate the compound symmetry
group, so the whole group maps $`O` into itself, and the orbit of $`x` lies in $`O`.

For the second statement, the orbits of a finite group have at most as many points as the group
has elements, so the orbits of $`G` are uniformly bounded, and $`G` is finite by
{bpref "uniform_orbits"}[].
:::

# Back to two disks

%%%
tag := "compound-two-disks"
number := false
%%%

The groups of the main theorem are compound symmetry groups in the plane $`X=\mathbb C` with two
balls: the closed disks of radii $`r_1` and $`r_2` about $`-1` and $`1`. Each disk carries the cyclic
group generated by its rotation through a fixed angle about its center, the restriction
({bpref "ball_restriction"}[]) of a rotation of the plane. The definition is
{bpref "group_orbit"}[]. Five facts of this appendix return for two disks.

* {bpref "compound_generators"}[]: the two turns generate the group, {bpref "generated_by_two"}[].
* {bpref "compound_support"}[]: points outside the two disks are fixed, and every other orbit stays
  inside them, {bpref "two_disk_support"}[].
* {bpref "compound_disjoint"}[]: disks that do not meet give the product of two cyclic groups,
  {bpref "disjoint_disks"}[].
* {bpref "uniform_orbits"}[]: with one bound for all orbits, a finitely generated group is finite,
  {bpref "two_disk_finite"}[]. This ends the finite half of the main theorem.
* {bpref "compound_monotone"}[]: larger radii give larger orbits, {bpref "radius_monotonicity"}[].

# Side remarks

%%%
tag := "compound-remarks"
number := false
%%%

*What the main theorem does not need.* No other statement depends on {bpref "compound_orbits"}[]
or {bpref "compound_finite"}[].

*The names in Lean.* The extension is `TDCSG.ballPerm c r`, of type
`(closedBall c r ≃ᵢ closedBall c r) →* Perm X`, for one center `c` and one radius `r`.
It forgets that an isometry preserves distances (`IsometryEquiv.toPerm`) and then extends by the identity
([`Equiv.Perm.ofSubtype`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/End.html#Equiv.Perm.ofSubtype)).
The group is `compoundSymmetryGroup c r H = ⨆ i, (H i).map (ballPerm (c i) (r i))`, where `c`
and `r` list the centers and radii, `H i` is the group chosen for ball `i`, and `⨆ i` takes the
subgroup of `Perm X` generated by the images.

*The figures.* The pictures at rest are drawn from exact points. While a point turns, the browser
moves it.

*Credit.* The two-disk groups were introduced by R. A. Hearn, W. Kretschmer, T. Rokicki,
B. Streeter and E. Vergo in
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950). The formulation
for balls in a pseudometric space is this library's.
