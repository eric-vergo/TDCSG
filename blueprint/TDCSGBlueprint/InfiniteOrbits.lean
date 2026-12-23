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
-- Film "Three more chords" (notes/storyboards.md, Chapter 6): `three-more-chords`.
%%%

_Was five special?_

Fifths of a turn gave us a chord, three words, and a point that never comes back. What about other
fractions? Write $`n` for the _order_: a move turns a disk clockwise by an $`n`th of a full turn. Both
disks have the same radius $`r`, and $`GG_n(r)` is the group of all rearrangements that the moves make.

For orders 8, 10 and 12 there is again a chord, and again an exact radius at which it starts to work.

:::figure TDCSGFigures.FilmFigures.threeMoreChords (label := "three-more-chords") (alt := "Two overlapping disks with a chord, for turns by an eighth, a tenth and a twelfth. The chord of order 8 is cut into five pieces. Turn by turn, a word carries each piece back onto the chord. Rolled up into a circle, the chord makes one turn by an irrational part of the circle. The same holds for the two other orders, and the marks of a point that jumps around the three circles never meet again.")
_Three more chords._ The left disk is blue, the right one rust, and the short marks on their rims show how they
turn. A letter $`a` turns the left disk clockwise by an eighth, $`b` the right one, and $`a^{-1}`, $`b^{-1}` turn
them back. Pieces 1 and 2 of a chord always move forward along it; all others, purple, move back. The short
line inside a circle shows where the ends of the chord meet. The pieces of the short chord of order 12 are
easier to see on its circle. In the last step the point of order 10 starts at the middle of its chord, the
two others at an end. Every turn of order 8 ends at exact places; how the chord bends into a circle is an
illustration.
:::

:::table +header
*
  * Order $`n`
  * Radius from which some orbit is infinite
  * Rounded
*
  * 5
  * $`\sqrt{3+\varphi}`
  * 2.1490
*
  * 8
  * $`\sqrt{10-5\sqrt2}`
  * 1.7114
*
  * 10
  * $`\sqrt{4-\varphi}`
  * 1.5434
*
  * 12
  * $`\sqrt{40-22\sqrt3}`
  * 1.3765
:::

Here $`\varphi=(1+\sqrt5)/2\approx1.618` is the golden ratio. That no smaller radius works is proved for
orders 8, 10 and 12 in {ref "walls-again"}[Chapter 7]. The
{ref "infinite-orbits-remarks"}[side remarks] say who found these numbers.

# Orders that stay finite

%%%
tag := "orders-always-finite"
number := false
%%%

Quarter turns fit a square grid, and sixths a triangular one. Every move sends a grid point to
a grid point, and a disk has room for only finitely many. Any other point is turned by one of a few
angles and then shifted by a grid vector, so it has finitely many places too.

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

So orders 1, 2, 3, 4 and 6 have no critical radius. For $`n=5` and for every $`n\ge7` some radius does
give an infinite group. _(Proved in Lean; both facts were known, see the side remarks.)_

# Larger disks never lose a place

%%%
tag := "larger-disks"
number := false
%%%

Suppose a point reaches some place with small disks. With larger disks it still can: repeat
the moves that carried it, and leave out those that missed it. So a point with infinitely many places
at one radius has them at every larger radius.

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

# Eighths and twelfths

%%%
tag := "orders-eight-twelve-chord"
number := false
%%%

For eighths the point to follow, called $`p^*`, lies on the rim of the left disk at the radius of the
table. A chord goes straight up from it.

:::figure TDCSGFigures.orderEight (label := "order-eight") (inline := true) (links := TDCSGFigures.orderEight_full) (alt := "Order eight: two closed disks about minus one and one, a critical point p-star on the left circle at the bottom of the lens, a vertical chord through it, and two orbit points q0 and q1 above it on the chord.")
Order 8, at the radius $`r_8=\sqrt{10-5\sqrt2}`: the two closed disks, their lens, and
the critical point $`p^*=1-2\zeta+\zeta^2-\zeta^3\approx0.293-1.121i`, $`\zeta=\exp(2\pi i/8)`, on
the left circle. On the vertical chord through $`p^*` lie the points
$`q_k=p^*+4i(\sqrt2-1)^{k+1}` of its orbit, drawn for $`k=0,1`;
{ref "smaller-copies"}[Smaller and smaller copies] explains them.
:::

Cut the first $`4-2\sqrt2\approx1.172` of this chord, measured from $`p^*`, into five pieces. Each piece
has its own word, which slides it along this segment. Read a word from left to right;
$`a` turns the left disk, $`b` the right one, and $`a^{-1}` and $`b^{-1}` turn them back. Roll the
segment up into a circle, and all five slides are one turn, by $`2-\sqrt2\approx0.586` of the circle, an
irrational number.

For twelfths, four pieces are enough. The chord leaves $`p^*` at a slant, in the direction
$`V=-1-\frac{\sqrt3}2+\frac i2`. The segment is $`14\sqrt3-24\approx0.249` times as long as $`V`, and
the turn is $`\sqrt3/3\approx0.577` of the circle, irrational too.

:::figure TDCSGFigures.orderTwelve (label := "order-twelve") (inline := true) (links := TDCSGFigures.orderTwelve_full) (alt := "Order twelve: two closed disks about minus one and one, a critical point p-star on the left circle at the lower right of the lens, the chord through it, and the orbit point q0 next to it on the chord.")
Order 12, at the radius $`r_{12}=\sqrt{40-22\sqrt3}`: the two closed disks, their lens, and the
critical point $`p^*=-2\zeta+4\zeta^2-3\zeta^3\approx0.268-0.536i`,
$`\zeta=\exp(2\pi i/12)`, on the left circle. On the chord through $`p^*`, in
the direction $`V=\zeta^5+\zeta^6`, lies the first orbit point $`q_0=p^*+(14-8\sqrt3)V`; the next
ones are too close to $`p^*` to draw apart.
:::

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

Repeated, this takes $`P(t)` to every $`P(t_k)`, with $`t_k` the fractional
part of $`t+k\tau`. No two agree, because $`(k-l)\tau` is never a whole number for $`k\ne l`. So every
point of the segment with $`0\le t<1` has infinitely many places. _(Proved on paper.)_

# Smaller and smaller copies

%%%
tag := "smaller-copies"
number := false
-- Film "Smaller and smaller copies" (notes/storyboards.md, Chapter 6): `smaller-copies`.
%%%

The upper bounds below reach infinitely many places of $`p^*` in a second way. For order 8, the four
moves $`b,b,a,b` carry $`p^*` to a point $`q_0` straight above it. Longer words carry it to $`q_1`,
about $`0.414` times as far away, to $`q_2`, again $`0.414` times as far, and so on. They crowd
together at $`p^*`.

:::figure TDCSGFigures.FilmFigures.smallerCopies (label := "copies-enlarged") (alt := "Two overlapping disks, for turns by an eighth. A point on the rim of the left disk is carried straight up by four turns, and by a longer word to a place above it that is nearer. More such places crowd down to the point. A tall box beside the disks enlarges them. At each further enlargement every place moves up to where the one above it was, so that the picture of the places stays the same.")
_Smaller and smaller copies._ Order 8 at the radius $`\sqrt{10-5\sqrt2}`. The points $`q_k` stand at the heights
$`4(\sqrt2-1)^{k+1}` above $`p^*`. The box shows the small frame around $`p^*` enlarged, with points and names
at their usual size; its open rings stay in place, at the heights to which the points come back. The blue
line is the rim of the left disk with its marks; it looks straighter the more it is enlarged. All places
are exact, at every time of the enlargement.
:::

Why such words for every $`k`? A finite collection of words moves stretches of the
chord around. Shrink the picture toward $`p^*` by the factor $`\sqrt2-1\approx0.414`: every shrunken
move can be put together from moves of the collection. So moves shrunken twice can be made too,
and so on. For order 12 the factor is $`2-\sqrt3\approx0.268`.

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

# Tenths: three words again

%%%
tag := "order-ten-chord"
number := false
%%%

As for fifths, we follow the center $`0` of the overlap, and three words are enough. But the chord of
order 5 lay in both disks, and this one sticks out of each at one end. Still, every letter
finds the whole piece in its own disk.

:::figure TDCSGFigures.orderTen (label := "order-ten") (inline := true) (links := TDCSGFigures.orderTen_full) (alt := "Order ten: two closed disks about minus one and one and a chord through zero from minus W on the right circle to W on the left circle, cut into three pieces numbered 1, 2, 3; the three words are written below.")
Order 10, at the radius $`r_{10}=\sqrt{4-\varphi}`: the two closed disks, their lens, and the
chord through $`0` from $`-W` on the right circle to $`W=\sqrt5\,u` on the left
circle, $`u=\exp(4\pi i/5)`. The cuts $`-\varphi^{-1}u` and $`u` divide it into the pieces 1, 2 and 3,
on which the words written below act as translations.
:::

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

At the radius $`\sqrt{4-\varphi}` some ends of pieces lie exactly on the rim of the disk about to turn.
Smaller disks miss them.

Rolled up, the chord is a circle of length $`2\sqrt5`, and all three words turn it by $`2\varphi-2`, a
part $`(\varphi-1)/\sqrt5\approx0.276` of the whole. This part is irrational, so $`0` never comes back.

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

# The upper bounds

%%%
tag := "even-upper-bounds"
number := false
%%%

The critical radius of order $`n` is the greatest lower bound of the radii at which
$`GG_n(r)` is infinite. A point with infinitely many places makes the group infinite, so each radius
found above is an upper bound.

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

The point $`p^*` is on the left circle at the stated radius. In ordinary coordinates it is
$`1-\frac{\sqrt2}2+\left(1-\frac{3\sqrt2}2\right)i` for order 8 and $`(2-\sqrt3)(1-2i)` for order 12.
For order 8,
$`p^*+1=2-\frac{\sqrt2}2+\left(1-\frac{3\sqrt2}2\right)i`, and the squares of the two parts are
$`\frac92-2\sqrt2` and $`\frac{11}2-3\sqrt2`, with sum $`10-5\sqrt2`. For order 12,
$`p^*+1=3-\sqrt3-2(2-\sqrt3)i`, and the squares are $`12-6\sqrt3` and $`28-16\sqrt3`, with sum
$`40-22\sqrt3`.
:::

Would smaller disks do? No, but that needs walls:
{ref "walls-again"}[Chapter 7].

# Side remarks

%%%
tag := "infinite-orbits-remarks"
number := false
-- TODO(credit): the thread links below go to pages, not to single posts. The repository records no link to the
-- single posts by benpuzzles (15 May 2022, 21 June 2022, 10 July 2023), and neither a link nor a forum name for
-- Hearn's post with the closed form for order 10.
%%%

*Who found the radii.* All three closed forms are in the [2023 paper](https://arxiv.org/abs/2302.12950)
by R. A. Hearn, W. Kretschmer, T. Rokicki, B. Streeter and E. Vergo, which obtains them from geometric
constructions. For orders 8 and 12 it calls one assumption unproved: that a certain limit point lies
on the rim. On the Twisty Puzzles forum:

* *Order 10.* The closed form is Hearn's, excerpted from the thread
  [Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
  on page 168 of D. Engel's
  [Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf), as
  $`\frac12\sqrt{14-2\sqrt5}=\sqrt{4-\varphi}`.
* *Orders 8 and 12.* The member benpuzzles posted them as candidates in May and June 2022
  ([page 12](http://web.archive.org/web/20230429111335/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=550),
  [page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).

In July 2023 benpuzzles announced proofs that the orbit of $`0` is infinite for order 10 at
$`\sqrt{4-\varphi}`, and that the group of order 12 is infinite at the larger radius
$`\sqrt2`
([page 14](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
We have not found these proofs in writing.

*What is proved here.* The infinite orbits at the three radii are proved in Lean. For orders 8 and 12
we found no earlier proof. The chord with an irrational turn is the argument known for order 5.

*Which orders can be infinite.* The 2023 paper proves that an infinite group exists for $`n=5` and
every $`n\ge7`, and states that the others are always finite. Jinny Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) proves both, and so does
Google DeepMind's [Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of the
paper. Here it is `TDCSG.CriticalRadius.infiniteRadii_nonempty_iff`.

*Larger disks.* That they lose no place was known: Hearn argues it on page 106 of Engel's manual, and
DeepMind's formalization proves it.

*In Lean.* For order 8 and $`r=\sqrt{10-5\sqrt2}`, `infinite_orbit_eightPoint` proves that every
$`P(t)` of {bpref "eight_twelve_rotation"}[] with $`0\le t<1` has an infinite orbit.

*Try it.* The program `tdcsg-orbit` lists the places of one point in exact
arithmetic, up to a limit you set ({repoFile "notes/engine.md"}[engine guide]). If it stops at
the limit, the orbit may still be finite. The results are not Lean theorems.
