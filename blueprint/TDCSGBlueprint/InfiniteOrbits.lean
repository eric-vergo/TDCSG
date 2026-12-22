/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigureTheorems
import TDCSG.CriticalRadius.Statements
import TDCSG.Finiteness
import TDCSG.Suspension.Partial

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "Infinite orbits for eighths, tenths and twelfths" =>

%%%
tag := "infinite-orbits"
htmlSplit := .never
-- Film place: chapter 6, central film "Three more chords" (notes/storyboards.md), under the opening text.
-- Until then the figures order-ten, order-eight and order-twelve below are its stills.
%%%

_Was five special?_

Fifths of a turn gave us a chord, three words, and a point that never comes back. This chapter asks
what happens when the two disks turn by some other fraction. Write $`n` for the _order_: a move
turns a disk clockwise by an $`n`th of a full turn. Both disks have the same order and the same
radius $`r`, and $`GG_n(r)` is the group of all rearrangements that these moves make.

For a few orders nothing infinite ever happens. For orders 8, 10 and 12 there is again a chord, and
again an exact radius at which it starts to work.

:::table +header
*
  * Order $`n`
  * One move
  * Radius from which some point has infinitely many places
  * Decimal value
*
  * 5
  * a fifth of a turn
  * $`\sqrt{3+\varphi}`
  * 2.1490
*
  * 8
  * an eighth
  * $`\sqrt{10-5\sqrt2}`
  * 1.7114
*
  * 10
  * a tenth
  * $`\sqrt{4-\varphi}`
  * 1.5434
*
  * 12
  * a twelfth
  * $`\sqrt{40-22\sqrt3}`
  * 1.3765
:::

Here $`\varphi=(1+\sqrt5)/2\approx1.618` is the golden ratio. This chapter proves that at these radii,
and at all larger ones, some point has infinitely many places. {ref "walls-again"}[Chapter 7] proves
that at smaller radii no point does. The closed forms for 8, 10 and 12 are older than these proofs;
the last section says who found them.

# Orders for which nothing infinite happens

%%%
tag := "orders-always-finite"
number := false
%%%

Turn by a quarter, or by a sixth. A quarter turn fits the pattern of a square grid, and a sixth of a
turn that of a triangular grid. However you mix the turns, every move sends a grid point to a grid
point, and a disk has room for only finitely many of them. A point that is not on the grid is not
much freer: each word turns it by one of a few angles and then shifts it by a grid vector.

The statement allows the two disks to have different orders and different radii.

:::theorem "crystallographic" (lean := "TDCSG.finite_GG") (uses := "group_orbit, generated_by_two, two_disk_support, two_disk_finite")
For two possibly unequal orders, the group is finite at every pair of radii if the least
common multiple of the orders is one of 1, 2, 3, 4 or 6.
:::

:::proof "crystallographic"
Both orders then divide 4, or both divide 6. Let $`M` be 4 or 6 accordingly, let
$`\eta=\exp(-2\pi i/M)`, and let $`\Lambda` be the set of all $`k+l\eta` with integers $`k` and $`l`:
the square grid for $`M=4`, the triangular grid for $`M=6`. Since $`\eta^2=-1` for $`M=4` and
$`\eta^2=\eta-1` for $`M=6`, the set $`\Lambda` is closed under addition, subtraction and
multiplication. It is also closed under complex conjugation, because $`\bar\eta` is $`-\eta` or
$`1-\eta`. It contains the turning factors of both disks, which are powers of $`\eta`.

*Claim.* For every element $`g` of the group and every point $`z` there are $`u` and $`t` in
$`\Lambda` with $`|u|=1` and $`g(z)=uz+t`. They may depend on $`z`. For a generator, either
$`g(z)=z`, or $`g(z)=c+\omega(z-c)` with $`c=\pm1` and $`\omega\in\Lambda`, and we take $`u=\omega`
and $`t=c-\omega c`. If the claim holds for $`g` and $`h`, then $`h(z)=u'z+t'` and
$`g(h(z))=u\,h(z)+t=uu'z+(ut'+t)`, so it holds for the composite. If it holds for $`g`, apply it at
the point $`g^{-1}(z)`: from $`z=u\,g^{-1}(z)+t` we get $`g^{-1}(z)=\bar uz-\bar ut`, since
$`\bar uu=1`. This proves the claim for all words.

Let $`\rho=1+\max(r_1,r_2)`. If this maximum is negative, both disks are empty and the group is
trivial. Otherwise take $`z` in the union of the two disks. Then $`g(z)` is in the union too, so
$`|z|\le\rho` and $`|g(z)|\le\rho`, and $`|t|=|g(z)-uz|\le2\rho`. A disk contains finitely many
points of $`\Lambda`. So there are finitely many pairs $`(u,t)`, and their number, which does not
depend on $`z`, bounds the number of places of $`z`. A point outside both disks has one place. All
orbits are thus bounded by one number, and {bpref "two_disk_finite"}[] says that the group is finite.
:::

For equal orders this settles 1, 2, 3, 4 and 6: such groups have no critical radius. For $`n=5` and
for every $`n\ge7` some radius does give an infinite group
(Lean: `TDCSG.CriticalRadius.infiniteRadii_nonempty_iff`). Both facts were known earlier. The
[2023 paper](https://arxiv.org/abs/2302.12950) on these groups proves that such a radius exists for
these $`n` and states that the group is always finite for the others. Jinny Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) proves both, and a
[Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of the 2023 paper by Google
DeepMind contains both as well.

# Larger disks never lose a place

%%%
tag := "larger-disks"
number := false
%%%

Before looking for infinite orbits, one general fact. Suppose a point can reach some place when the
disks are small. With larger disks it can still reach it: whenever a move of a small disk carried the
point, the same move of the larger disk carries it to the same spot, and whenever the small disk
missed the point, we leave that move out. So a point with infinitely many places keeps them when the
disks grow, and it is enough to find infinitely many places at one radius.

:::theorem "radius_monotonicity" (lean := "TDCSG.orbit_mono, TDCSG.finite_GG_of_le") (uses := "group_orbit, generated_by_two, compound_monotone")
Enlarging either disk can only enlarge each point orbit. If the larger-radius group is finite,
the uniform bound on its orbit sizes also bounds every orbit at the smaller radii, so the
smaller-radius group is finite.
:::

:::proof "radius_monotonicity"
Let the radii $`r_1\le r_1'` and $`r_2\le r_2'` be given, and let $`O` be the orbit of a point
$`p` under the group at the larger radii. Each generator at the smaller radii is the rotation of
a smaller disk extended by the identity. On the smaller disk it agrees with the generator of the
larger group for the same center, because both act there as the same rotation, and off the
smaller disk it is the identity. So it maps $`O` into $`O`, and so does its inverse. By the
monotonicity lemma {bpref "compound_monotone"}[] the whole group at the smaller radii maps $`O` into
itself, and the orbit of $`p` at the smaller radii, which contains $`p`, lies in $`O`. For the group
statement, the orbits of the finite larger group have at most as many points as the group has
elements. So the orbits of the finitely generated smaller group are uniformly bounded, and it is
finite.
:::

# Tenths: three words again

%%%
tag := "order-ten-chord"
number := false
%%%

Order 10 is the closest relative of order 5. The chord again passes through $`0`, and three words
are again enough. They are shorter than those for fifths. As before, a word is a list of moves read
from left to right; $`a` turns the left disk, $`b` the right one, and $`a^{-1}` and $`b^{-1}` turn
them back.

:::figure TDCSGFigures.orderTen (label := "order-ten") (inline := true) (links := TDCSGFigures.orderTen_spec) (alt := "Order ten: two closed disks about minus one and one and a chord through zero from minus W on the right circle to W on the left circle, cut into three pieces numbered 1, 2, 3; the three words are written below.")
Order 10, at the radius $`r_{10}=\sqrt{4-\varphi}`: the closed disks about $`-1` and $`1`, their
lens, and the chord through $`0` from $`-W` on the right circle to $`W=\sqrt5\,u` on the left
circle, $`u=\exp(4\pi i/5)`. The cuts $`-\varphi^{-1}u` and $`u` divide it into the pieces numbered
1, 2 and 3, on which the words written below act as translations, together a rotation of the
chord by $`2\varphi^{-1}u` modulo $`2\sqrt5\,u`; the orbit of $`0` is infinite.
:::

There is one difference from Chapter 2. That chord lay in both disks. This one sticks out of each
disk at one end: its upper left end is only in the left disk, its lower right end only in the right
one. The words are chosen so that every letter still finds the whole piece in its own disk.

:::lemma_ "order_ten_words" (lean := "TDCSG.Ten.applyWord_word₁, TDCSG.Ten.applyWord_word₂, TDCSG.Ten.applyWord_word₃, TDCSG.Ten.norm_embed_pointW_add_one_sq") (uses := "disk_rotation")
Let $`n=10`, $`u=\exp(4\pi i/5)` and $`r\ge\sqrt{4-\varphi}`. The word $`bba^{-1}b^{-1}` sends $`su`
to $`(s+2\varphi-2)u` for $`-\sqrt5\le s\le1-\varphi`. The word $`aba^{-1}a^{-1}` does the same for
$`1-\varphi\le s\le1`. The word $`aaab^{-1}b^{-1}b^{-1}` sends $`su` to $`(s-2\varphi)u` for
$`1\le s\le\sqrt5`. The end $`\sqrt5\,u` of the chord satisfies $`|\sqrt5\,u+1|^2=4-\varphi`.
:::

:::proof "order_ten_words"
Take $`r=\sqrt{4-\varphi}` first. Follow the two ends of each piece through its word, and before each
letter write down the squared distance from the end to the center of that letter's disk. Only two
numbers ever occur, $`2-\varphi` and $`4-\varphi`.

* $`bba^{-1}b^{-1}`, from $`s=-\sqrt5`: $`4-\varphi`, $`4-\varphi`, $`4-\varphi`, $`2-\varphi`.
  From $`s=1-\varphi`: $`2-\varphi`, $`2-\varphi`, $`4-\varphi`, $`4-\varphi`.
* $`aba^{-1}a^{-1}`, from $`s=1-\varphi`: $`4-\varphi`, $`4-\varphi`, $`2-\varphi`, $`2-\varphi`.
  From $`s=1`: $`2-\varphi`, $`4-\varphi`, $`4-\varphi`, $`4-\varphi`.
* $`aaab^{-1}b^{-1}b^{-1}`, from $`s=1`: $`2-\varphi` three times, then $`4-\varphi` three times.
  From $`s=\sqrt5`: $`4-\varphi` three times, then $`2-\varphi` three times.

None exceeds $`r^2=4-\varphi`, so before each letter both ends lie in that letter's closed disk. A
disk is convex, so the whole piece between them lies in it, and the letter turns the whole piece. At a
larger radius the same tests hold.

A word is therefore a composite of rotations on its piece. In each word there are as many inverse
letters as other letters, so the turning angles cancel and the composite is a translation. Its
amount is read off at one end: the ends $`-\sqrt5`, $`1-\varphi` and $`1` go to $`-1`, $`\varphi-1`
and $`-\sqrt5`. Since $`\sqrt5=2\varphi-1`, these are the translations stated. Finally
$`|\sqrt5\,u+1|^2=5+2\sqrt5\cos(4\pi/5)+1=6-\sqrt5\,\varphi=4-\varphi`, because
$`\cos(4\pi/5)=-\varphi/2` and $`\sqrt5\,\varphi=2\varphi^2-\varphi=\varphi+2`.
:::

Where does the radius $`\sqrt{4-\varphi}` come from? Each word has moments at which an end of its piece
is exactly this far from the center of the disk about to turn, so that it lies on the rim. In smaller disks these three words no longer
cover the chord.

Join the two ends of the chord to make a circle of length $`2\sqrt5`. All three words are then the
same turn of this circle, by $`2\varphi-2`, a part $`(\varphi-1)/\sqrt5\approx0.276` of the whole.
This part is irrational, so $`0` never comes back.

:::theorem "order_ten_orbit" (lean := "TDCSG.Ten.exists_mem_orbit, TDCSG.Ten.infinite_orbit_zero") (uses := "group_orbit, generated_by_two, order_ten_words")
Let $`n=10` and $`r\ge\sqrt{4-\varphi}`. For every natural number $`k` the orbit of $`0` contains a
point $`s_ku` with $`-\sqrt5\le s_k<\sqrt5` and $`s_k\equiv k(2\varphi-2)\pmod{2\sqrt5}`. The orbit of
$`0` is infinite.
:::

:::proof "order_ten_orbit"
Start with $`s_0=0`. Given $`s_k`, use the first word if $`s_k\le1-\varphi`, the second if
$`1-\varphi<s_k<1` and the third if $`s_k\ge1`. By the lemma the new point is $`s_{k+1}u` with
$`-\sqrt5\le s_{k+1}<\sqrt5`. The parameter grew by $`2\varphi-2` or by
$`-2\varphi=(2\varphi-2)-2\sqrt5`. So the congruence holds by induction, and every $`s_ku` is in the
orbit of $`0`, because each letter is a generator or the inverse of one.

If $`s_k=s_l`, then $`(k-l)(2\varphi-2)=m(4\varphi-2)` for some integer $`m`. As $`\varphi` is
irrational, the coefficients of $`\varphi` agree, $`k-l=2m`, and so do the rest, $`k-l=m`. Hence
$`m=0` and $`k=l`. The points $`s_ku` are pairwise distinct.
:::

# Eighths and twelfths: a chord through a special point

%%%
tag := "orders-eight-twelve-chord"
number := false
%%%

For eighths and twelfths the center $`0` of the overlap is not the point to follow. The point to
follow, called $`p^*`, lies on the rim of the left disk when the disks have the radius of the table.

:::figure TDCSGFigures.orderEight (label := "order-eight") (inline := true) (links := TDCSGFigures.orderEight_spec) (alt := "Order eight: two closed disks about minus one and one, a critical point p-star on the left circle at the bottom of the lens, a vertical chord through it, and two orbit points q0 and q1 above it on the chord.")
Order 8, at the radius $`r_8=\sqrt{10-5\sqrt2}`: the closed disks about $`-1` and $`1`, their lens,
and the critical point $`p^*=1-2\zeta+\zeta^2-\zeta^3`, $`\zeta=\exp(2\pi i/8)`, on the left circle
and inside the right disk. On the vertical chord through $`p^*` lie the points
$`q_k=p^*+4i(\sqrt2-1)^{k+1}` of its orbit, drawn for $`k=0,1`; they accumulate at $`p^*`, so the
orbit is infinite.
:::

:::figure TDCSGFigures.orderTwelve (label := "order-twelve") (inline := true) (links := TDCSGFigures.orderTwelve_spec) (alt := "Order twelve: two closed disks about minus one and one, a critical point p-star on the left circle at the lower right of the lens, the chord through it, and the orbit point q0 next to it on the chord.")
Order 12, at the radius $`r_{12}=\sqrt{40-22\sqrt3}`: the closed disks about $`-1` and $`1`, their
lens, and the critical point $`p^*=-2\zeta+4\zeta^2-3\zeta^3`, $`\zeta=\exp(2\pi i/12)`, on the left
circle and inside the right disk. The chord through $`p^*` runs in the direction
$`V=\zeta^5+\zeta^6`; on it lies the first orbit point $`q_0=p^*+(14-8\sqrt3)V`, and the points
$`p^*+2(2-\sqrt3)^{k+2}V` that follow accumulate at $`p^*`, too close to draw apart.
:::

In ordinary coordinates $`p^*=1-\frac{\sqrt2}2+\left(1-\frac{3\sqrt2}2\right)i\approx0.293-1.121i` for
order 8, and $`p^*=(2-\sqrt3)(1-2i)\approx0.268-0.536i` for order 12. A segment of the chord starts at
$`p^*`. For order 8 it goes straight up and has length $`4-2\sqrt2\approx1.172`. For order 12 it goes
in the direction $`V=-1-\frac{\sqrt3}2+\frac i2` and is $`14\sqrt3-24\approx0.249` times as long as
$`V`.

The segment is cut in pieces, five for order 8 and four for order 12. Each piece has its own word,
which slides it along the segment. Roll the segment up into a circle, and all the slides are one and
the same turn: $`2-\sqrt2\approx0.586` of the circle for order 8, and $`\sqrt3/3\approx0.577` of it
for order 12. Both numbers are irrational.

:::theorem "eight_twelve_rotation" (lean := "TDCSG.Suspension.Partial.eight_rotation, TDCSG.Suspension.Partial.twelve_rotation, TDCSG.Suspension.Partial.eight_irrational, TDCSG.Suspension.Partial.twelve_irrational") (uses := "disk_rotation")
For order 8 put $`P(t)=p^*+(4-2\sqrt2)\,t\,i` and $`\tau=2-\sqrt2`. For order 12 put
$`P(t)=p^*+(14\sqrt3-24)\,t\,V` and $`\tau=\sqrt3/3`. Let $`r\ge\sqrt{10-5\sqrt2}`, respectively
$`r\ge\sqrt{40-22\sqrt3}`. There is a finite list of words, five for order 8 and four for order 12,
such that for every $`t` with $`0\le t<1` one of them, with each letter applied to a point of its own
disk, sends $`P(t)` to $`P(t')`, where $`t'` is the fractional part of $`t+\tau`. The number $`\tau`
is irrational.
:::

:::proof "eight_twelve_rotation"
Measure along the segment by the number $`s` with $`0\le s\le L`: the point is $`p^*+si` with
$`L=4-2\sqrt2` for order 8, and $`p^*+sV` with $`L=14\sqrt3-24` for order 12. The pieces, each
starting where the one before it ends, their words, and the amounts by which the words move $`s` are
as follows.

Order 8:

* up to $`s=3\sqrt2-4`, by $`12-8\sqrt2`:
  $`b^{2}a^{2}babab^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}`
* up to $`s=6\sqrt2-8`, by $`12-8\sqrt2`:
  $`b^{2}aba^{-1}b^{-1}a^{-1}b^{-1}a^{-2}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}`
* up to $`s=2\sqrt2-2`, by $`8-6\sqrt2`:
  $`ba^{-1}b^{-1}a^{-1}b^{-1}a^{-1}bab^{2}aba^{-1}b^{-2}a^{-1}ba`
* up to $`s=5\sqrt2-6`, by $`8-6\sqrt2`: $`abab^{-1}a^{-1}ba^{-1}b^{-2}a^{-1}ba`
* up to $`s=4-2\sqrt2`, by $`8-6\sqrt2`:
  $`b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}`

Order 12:

* up to $`s=11\sqrt3-19`, by $`14-8\sqrt3`:
  $`a^{-1}b^{-1}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-1}aba^{-1}ba^{2}b^{2}ababa`
* up to $`s=22\sqrt3-38`, by $`14-8\sqrt3`: $`babab^{-1}a^{-1}ba^{-1}b^{-2}`
* up to $`s=3\sqrt3-5`, by $`38-22\sqrt3`:
  $`bababab^{-1}a^{-1}b^{-1}a^{-1}b^{-1}aba^{-1}b^{-1}a^{-1}bab^{-1}aba^{-1}bab^{-1}a^{-1}b^{-2}`
* up to $`s=14\sqrt3-24`, by $`38-22\sqrt3`:
  $`bab^{-1}a^{-1}baba^{-1}b^{-1}abab^{-1}a^{-1}ba^{-1}b^{-1}abab^{-1}a^{-1}bababab^{2}a^{2}`

*Each letter turns the whole piece.* Take the smallest radius allowed. Follow both ends of a piece
through its word. Before each letter, the squared distance from each end to the center of the
letter's disk is a number $`x+y\sqrt2`, respectively $`x+y\sqrt3`, with rational $`x` and $`y`, and it
is at most $`10-5\sqrt2`, respectively $`40-22\sqrt3`. This is a finite list of comparisons between
explicit numbers, decided in integer arithmetic. Disks are convex, so the whole piece lies in the
letter's disk and is turned by it. In a larger disk the same holds.

*The word is a slide.* The exponents in each word add up to a multiple of $`n`, so the turning angles
add up to full turns and the composite is a translation. Its amount is computed at one end of the
piece, and it is the one listed.

*The slides are one turn of the circle.* The first amount is $`L\tau`: indeed
$`(4-2\sqrt2)(2-\sqrt2)=12-8\sqrt2` and $`(14\sqrt3-24)\sqrt3/3=14-8\sqrt3`. The second amount is
$`L\tau-L`. The first amount is used for $`s` up to $`L-L\tau`, which is $`6\sqrt2-8`, respectively
$`22\sqrt3-38`, and the second for larger $`s`. With $`s=Lt` this says that $`t` goes to $`t+\tau` or
to $`t+\tau-1`, whichever lies between $`0` and $`1`. At the common end $`t=1-\tau` the second amount
is the right one, and the word of the later piece gives it.

In Lean the kernel makes the comparisons for the words `eightWords` and `twelveWords`
(`TDCSG.Suspension.Partial`). Those words are longer. Cancelling neighbors $`aa^{-1}`, $`a^{-1}a`,
$`bb^{-1}` and $`b^{-1}b` turns them into the words above, and a cancelled pair does not change where
any point goes.
:::

Now apply the theorem again and again. Starting from $`P(t)`, the places $`P(t_k)` with $`t_k` the
fractional part of $`t+k\tau` are all reached, and no two of them agree, because $`(k-l)\tau` is
never a whole number for $`k\ne l`. So every point of the segment with $`0\le t<1` has infinitely many
places. _(Proved on paper.)_ In Lean this last step is `infinite_orbit_eightPoint` for
order 8 at the radius $`\sqrt{10-5\sqrt2}`. The next section has a Lean proof for the point $`p^*`, for
both orders, at the radius of the table and at every larger one.

# Smaller and smaller copies

%%%
tag := "smaller-copies"
number := false
-- Film place: chapter 6, second film "Smaller and smaller copies" (notes/storyboards.md), after the first
-- paragraph. Until then the figure order-eight above shows its first two points.
%%%

There is a second way to see that $`p^*` has infinitely many places, and it is the one on which the
Lean theorems of this chapter rest. For order 8, the four moves $`b,b,a,b` carry $`p^*` to a point
$`q_0` straight above it. A longer word carries $`p^*` to a point $`q_1`, about $`0.414` times as far
away. Another one reaches $`q_2`, again $`0.414` times as far, and so on. The places $`q_k` crowd
together at $`p^*` and never end.

Why should there be such words for every $`k`? Near $`p^*` the chord looks like a smaller copy of
itself. A certain finite collection of words moves stretches of the chord around. Shrink the
picture toward $`p^*` by the factor $`\sqrt2-1\approx0.414`. Every one of the shrunken moves can again be
put together from moves of the collection. So the shrunken moves can be made as well, and then
those shrunken twice, and so on. For order 12 the factor is $`2-\sqrt3\approx0.268`.

:::theorem "shrinking_copies" (lean := "TDCSG.CriticalRadius.mem_orbit_pStar_eight_pow, TDCSG.CriticalRadius.mem_orbit_pStar_twelve_pow, TDCSG.CriticalRadius.mem_orbit_pStar_eight, TDCSG.CriticalRadius.mem_orbit_pStar_twelve") (uses := "group_orbit, generated_by_two")
Let $`k` be a natural number. For order 8 and $`r\ge\sqrt{10-5\sqrt2}` the orbit of $`p^*` contains
$`p^*+4i(\sqrt2-1)^{k+1}`. For order 12 and $`r\ge\sqrt{40-22\sqrt3}` it contains
$`p^*+2(2-\sqrt3)^{k+2}V`.
:::

:::proof "shrinking_copies" (lean := "TDCSG.Eight.applyWord_seed, TDCSG.Eight.realizeOK_family, TDCSG.Eight.closureOK_family, TDCSG.Twelve.applyWord_seed, TDCSG.Twelve.realizeOK_family, TDCSG.Twelve.closureOK_family")
*The first point.* For order 8 the word $`bbab` takes $`p^*` through points whose squared distances
from the centers used are $`6-3\sqrt2`, $`6-3\sqrt2`, $`14-9\sqrt2` and $`22-15\sqrt2`, all less than
$`10-5\sqrt2`. So all four letters act, and the result is $`p^*+4(\sqrt2-1)i`. For order 12 the word
$`babbaa` meets the squared distances $`32-18\sqrt3`, $`22-12\sqrt3`, $`12-6\sqrt3`, $`12-6\sqrt3`,
$`22-12\sqrt3` and $`22-12\sqrt3`, all less than $`40-22\sqrt3`, and the result is
$`p^*+(14-8\sqrt3)V=p^*+2(2-\sqrt3)^2V`.

*The collection.* Write a point of the chord as its parameter $`s`, with $`p^*` at $`s=0`, and let
$`\varepsilon=\sqrt2-1` for order 8 and $`\varepsilon=2-\sqrt3` for order 12. Consider a finite
collection of maps $`f`, each of the form $`s\mapsto s+c` or $`s\mapsto c-s` on a closed interval
$`D_f`, with two properties.

1. Each $`f` is made by a word $`w_f`: on the points with parameters in $`D_f` every letter of $`w_f`
   turns the point it is given, and the word acts as $`f`.
2. For each $`f`, the shrunken interval $`\varepsilon D_f` is a union of finitely many closed
   intervals, and on each of them the shrunken map $`s\mapsto\varepsilon f(s/\varepsilon)` is a
   composite $`g_1`, then $`g_2`, up to $`g_l`, of maps of the collection, each applied inside its own
   interval.

*Then the maps shrunken $`k` times are also made by words.* That is, for all $`k`, all $`f` and all
$`s` in $`\varepsilon^kD_f`, the point with parameter $`\varepsilon^kf(s/\varepsilon^k)` is in the
orbit of the point with parameter $`s`. For $`k=0` this is property 1. Suppose it holds for $`k`, and
let $`s` be in $`\varepsilon^{k+1}D_f`. Then $`s_0=s/\varepsilon^k` is in $`\varepsilon D_f`. By
property 2 there are $`g_1,\ldots,g_l` with $`s_i=g_i(s_{i-1})`, $`s_{i-1}\in D_{g_i}` and
$`s_l=\varepsilon f(s_0/\varepsilon)`. By the case $`k`, the point $`\varepsilon^ks_i` is in the orbit
of $`\varepsilon^ks_{i-1}`. Going from $`i=1` to $`i=l`, the point
$`\varepsilon^ks_l=\varepsilon^{k+1}f(s/\varepsilon^{k+1})` is in the orbit of $`s`.

*Conclusion.* For both orders there is such a collection. It has 31 maps for order 8 and 30 for order
12, and it contains the map of the word $`bbab`, respectively $`babbaa`, with $`0` in its interval. It
is listed word by word, with the intervals and the composites, in Appendix A of the notes
{repoFile "notes/proofs/critical-radius-n8.md"}[The critical radius of GG₈] and
{repoFile "notes/proofs/critical-radius-n12.md"}[The critical radius of GG₁₂]. The two properties are
finitely many comparisons between explicit numbers, and the Lean kernel makes them. Applying the
previous step to this map at $`s=0` gives the points
$`p^*+\varepsilon^k\cdot4(\sqrt2-1)i`, respectively $`p^*+\varepsilon^k\cdot2(2-\sqrt3)^2V`. The tests
are made at the smallest radius, and they hold in larger disks as well.
:::

# The upper bounds

%%%
tag := "even-upper-bounds"
number := false
%%%

Recall that the critical radius of order $`n` is the greatest lower bound of the radii at which
$`GG_n(r)` is infinite. A single point with infinitely many places already makes the group infinite,
since finitely many rearrangements could take it to only finitely many places. So each radius found
above is an upper bound for a critical radius.

:::theorem "other_upper" (lean := "TDCSG.CriticalRadius.criticalRadius_eight_le, TDCSG.CriticalRadius.criticalRadius_ten_le, TDCSG.CriticalRadius.criticalRadius_twelve_le, TDCSG.CriticalRadius.infinite_orbit_zero_ten, TDCSG.CriticalRadius.infinite_orbit_pStar_eight, TDCSG.CriticalRadius.infinite_orbit_pStar_twelve, TDCSG.CriticalRadius.pStar_eight_mem_sphere, TDCSG.CriticalRadius.pStar_twelve_mem_sphere") (uses := "critical_radius_def, infinite_of_orbit, generated_by_two, order_ten_orbit, shrinking_copies")
The critical radii for orders 8, 10 and 12 are at most
$`\sqrt{10-5\sqrt2}`, $`\sqrt{4-\varphi}`, and $`\sqrt{40-22\sqrt3}` respectively.
At order ten the witness is the orbit of zero. At orders eight and twelve the witness is the
point $`p^*`, which lies on the boundary circle of the left disk at the stated radius, and its
orbit is infinite at that radius and every larger one.
:::

:::proof "other_upper"
For order 10 the orbit of $`0` is infinite by {bpref "order_ten_orbit"}[]. For orders 8 and 12 the
points of {bpref "shrinking_copies"}[] are pairwise distinct, because the powers of a number strictly
between $`0` and $`1` are distinct, so the orbit of $`p^*` is infinite. An infinite orbit forces an
infinite group by {bpref "infinite_of_orbit"}[], and the critical radius is at most every radius with
an infinite group.

The point $`p^*` is on the left circle at the stated radius. For order 8,
$`p^*+1=2-\frac{\sqrt2}2+\left(1-\frac{3\sqrt2}2\right)i`, and the squares of the two parts are
$`\frac92-2\sqrt2` and $`\frac{11}2-3\sqrt2`, with sum $`10-5\sqrt2`. For order 12,
$`p^*+1=3-\sqrt3-2(2-\sqrt3)i`, and the squares are $`12-6\sqrt3` and $`28-16\sqrt3`, with sum
$`40-22\sqrt3`.
:::

So the three radii are upper bounds. Could a cleverer point have infinitely many places in slightly
smaller disks? Nothing in this chapter rules it out. In smaller disks our words stop working, but
that says something about these words only. The answer is no, and it needs walls. That is
{ref "walls-again"}[Chapter 7].

# Side remarks

%%%
tag := "infinite-orbits-remarks"
number := false
-- TODO(credit): the thread links below go to pages, not to single posts. The repository records no link to the
-- single posts by benpuzzles (15 May 2022, 21 June 2022, 10 July 2023), and neither a link nor a forum name for
-- Hearn's post with the closed form for order 10.
%%%

*Who found these numbers.*

* *Order 10.* The closed form is Hearn's. It is excerpted from the forum thread
  [Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
  on page 168 of D. Engel's
  [Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf), in the form
  $`\frac12\sqrt{14-2\sqrt5}`, the same number as $`\sqrt{4-\varphi}`. In July 2023 the forum member
  benpuzzles announced a proof that the group is infinite at this radius, by an infinite orbit of the
  center $`0`
  ([page 14 of the thread](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
  We have not found that proof in writing.
* *Orders 8 and 12.* The closed forms were posted as candidates by benpuzzles in May and June 2022
  ([page 12](http://web.archive.org/web/20230429111335/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=550)
  and
  [page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)
  of the thread). The post of July 2023 also announces a proof that the group of order 12 is infinite at
  the radius $`\sqrt2\approx1.4142`, which is larger than $`1.3765`
  ([page 14](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
  We have not found that proof either.
* All three closed forms are in the [2023 paper](https://arxiv.org/abs/2302.12950) by R. A. Hearn,
  W. Kretschmer, T. Rokicki, B. Streeter and E. Vergo, which obtains them from geometric
  constructions. For orders 8 and 12 it says that its construction rests on an unproved assumption: that a
  certain limit point lies on the rim.
* *What is proved here.* The infinite orbits at the three radii are proved in Lean. For orders 8 and 12
  we found no earlier proof. The argument with a chord and an irrational turn is the one known for
  order 5.

*Larger disks.* That an infinite orbit stays infinite in larger disks was known. Hearn gave an argument
for it on the forum, excerpted on page 106 of Engel's manual, and the Lean formalization by Google
DeepMind mentioned above also contains monotonicity in the radius.

*The names in Lean.* The segment of the chord is `eightPoint` or `twelvePoint` in
`TDCSG.Suspension.Partial`, the point $`p^*` is `TDCSG.Eight.pStar` or `TDCSG.Twelve.pStar`, and the
chord of order 10 is described by `TDCSG.Ten.dirU` and `TDCSG.Ten.pointW`.

*Following a point yourself.* The program `tdcsg-orbit` in this repository lists the places of one
point. It represents a cyclotomic integer, that is, a whole-number combination of powers of $`\zeta`,
by its coefficients. Rotations operate on these integers, and the disk test is exact also on the rim.
The program starts from a given point and applies both moves and their inverses, nearest places first.
If it runs out of new places, the list is complete for this point. If it reaches its limit on the
number of places, the eventual size stays undetermined. Its results are computations, not Lean
theorems. Run `lake test` for its self-tests, and see the
{repoFile "notes/engine.md"}[engine guide] for reproducible commands and the syntax of exact radii.
