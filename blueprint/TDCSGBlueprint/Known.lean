/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigures
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.LensBranch
import TDCSG.CriticalRadius.RotationCentresSeven
import TDCSG.CriticalRadius.SevenFrontier
import TDCSG.CriticalRadius.Statements
import TDCSG.CriticalRadius.SwitchGraph
import TDCSG.CriticalRadius.UniformUpperBound
import TDCSG.InfiniteOrder.Exchange
import TDCSG.InfiniteOrder.Statements
import TDCSG.Supercritical.Height
import TDCSG.Supercritical.Thresholds
import TDCSG.Tensor.CapacitySynthesisMixed

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "What else is known" =>

%%%
tag := "known"
htmlSplit := .never
-- Film "The map of critical radii" (notes/storyboards.md, Chapter 8): `critical-map`.
%%%

_Four orders are settled. What about the others, and what happens beyond the critical radius?_

The critical radius $`r_c(n)` for turns of order $`n` is known exactly for $`n=5,8,10,12`. For the others
there are bounds and computed values. A statement with a Lean panel is proved in Lean,
_(Proved on paper.)_ is not checked by a computer, _(Numerical.)_ is only suggested by a computation,
_(Known.)_ is older than this work.

:::figure TDCSGFigures.FilmFigures.criticalMap (label := "critical-map") (alt := "The order of the turns goes to the right, the radius upward. Exact points stand at the orders 5, 8, 10 and 12, a small bar at 7 with its two bounds enlarged beside it, and open rings for computed values at 9 and 11. A curve is drawn below all of them. Then the map is squeezed to the orders up to 60: the points come down to the curve, and a band that closes holds them from the order 25 on.")
_The map of critical radii._ The order $`n` of the turns goes to the right, and the radius $`r` upward from $`r=1`,
where the two disks touch. A filled point is an exact value and the flat bar an interval between two bounds,
both proved in Lean. An open ring is a value found by computation, from
[the 2023 paper](https://arxiv.org/abs/2302.12950), with no proof. Order 6 has no critical radius: that group
is finite for every $`r`. Only whole orders have a meaning: between them the curves lead the eye. Both
curves are proved bounds, the lower one for every order that has a critical radius, the upper one from
order 25 on.
:::

# The map of critical radii

%%%
tag := "known-map"
number := false
%%%

For $`n=1,2,3,4,6` the group is finite at every radius ({bpref "crystallographic"}[]). For every other
$`n` it is infinite from the critical radius on ({bpref "matching_order_attainment"}[]).
That such radii exist is in the 2023 paper below and in Jinny Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948).
_(Known.)_ In Lean it is
`TDCSG.CriticalRadius.infiniteRadii_nonempty_iff`.

:::table +header
*
  * $`n`
  * lower bound $`g(n)`
  * numerical value
  * proved
*
  * 5
  * 1.940086
  * 2.148961
  * $`r_c(5)=\sqrt{3+\varphi}\approx2.148961`
*
  * 7
  * 1.583048
  * 1.623574
  * $`1.621<r_c(7)\le1.623576155884372`
*
  * 8
  * 1.473626
  * 1.711411
  * $`r_c(8)=\sqrt{10-5\sqrt2}\approx1.711412`
*
  * 9
  * 1.391338
  * 1.408482
  * $`r_c(9)\ge g(9)`
*
  * 10
  * 1.328131
  * 1.543357
  * $`r_c(10)=\sqrt{4-\varphi}\approx1.543362`
*
  * 11
  * 1.278666
  * 1.290582
  * $`r_c(11)\ge g(11)`
*
  * 12
  * 1.239314
  * 1.376547
  * $`r_c(12)=\sqrt{40-22\sqrt3}\approx1.376547`
:::

*The last column* is proved in Lean ({bpref "critical_radius_five"}[], {bpref "other_exact"}[] and
below). The exact numbers go back to R. A. Hearn and to the forum member benpuzzles
({ref "chord"}[Chapters 2] and {ref "infinite-orbits"}[6]); we know of
no earlier written proof that the groups are finite below them, nor, for orders 8, 10 and 12, that they are
infinite there. The lower bound is $`g(n)=\sqrt{5-4\cos(2\pi/n)}`.

*The numerical column* is from the 2023 paper
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950) by R. A. Hearn, W. Kretschmer,
T. Rokicki, B. Streeter and E. Vergo. _(Known. Numerical.)_ They followed at least $`10^{10}` images of a
point for each entry and expect about five correct decimals.

For large $`n` the critical radius comes down to $`1` along the curve $`g(n)`
({bpref "large_order_lower"}[], {bpref "large_order_upper"}[]).

# One word, repeated for ever

%%%
tag := "known-infinite-order"
number := false
-- Film: chapter 8, small film "Infinite order" (notes/storyboards.md, Chapter 8): the word ab^{-1}
-- at the radius sqrt(3+phi), replayed on the chord. It stands after the statement "power_words".
-- The film `cut-slide-repeat` of Chapter 2 shows the same exchange.
%%%

A rearrangement has _infinite order_ if no number of repetitions brings every point home. Does every
infinite two-disk group contain an element of infinite order? The 2023 paper asks this. Some infinite groups
of box exchanges have none
([Y. Cornulier and O. Lacourte](https://arxiv.org/abs/2209.02300)). For fifths the answer is yes.

On the chord of {ref "chord"}[Chapter 2] three words did the work, one for each piece. On its
piece, each acts like $`ab^{-1}` repeated 7, 7 or 9 times.

:::theorem "infinite_order_five" (lean := "TDCSG.InfiniteOrder.Statements.orderOf_five, TDCSG.InfiniteOrder.Statements.infinite_five_iff, TDCSG.InfiniteOrder.Statements.exists_five_iff") (uses := "critical_radius_five, exchange_lemma")
At the critical radius $`\sqrt{3+\varphi}` the elements $`ab^{-1}` and $`ab^2` of $`GG_5` have
infinite order. For every real $`r`, the group $`GG_5(r)` is infinite if and only if it contains an
element of infinite order, and this happens exactly for $`r\ge\sqrt{3+\varphi}`.
:::

_(The case of_ $`ab^{-1}` _at this radius is known: the 2023 paper, which omits the proof.)_ We know of
no earlier written proof, nor of earlier elements of infinite order at the larger radii.

:::proof "infinite_order_five" (uses := "power_words")
The case of $`ab^{-1}` at $`\sqrt{3+\varphi}` is {bpref "power_words"}[]. For $`r<\sqrt{3+\varphi}`
the group is finite by {bpref "critical_radius_five"}[], and a finite group has no element of
infinite order. A group with an element of infinite order is infinite. It remains to find an element
for each $`r\ge\sqrt{3+\varphi}`. Three words cover this half-line:

* the word $`ab^2` for $`\sqrt{3+\varphi}\le r\le2.5539`;
* a word made of 36 powers of generators for $`2.5534\le r\le3`;
* a word made of 34 powers of generators for all $`r\ge2.9149`.

For each of them the powers of the word exchange two neighboring intervals of a line as in
{bpref "exchange_lemma"}[]. *This part is proved by computation inside Lean.* For each word there is
a table. It follows the points of the two intervals letter by letter, for a whole range of radii at
once. Write the radius as $`r=|P+1+cU|` and the point as $`P+\tau U`, where $`P` and $`U` are sums
of fifth roots of unity with integer coefficients. Every question “is the point in the disk?” is
then the sign of a polynomial that has degree one in $`c` and degree two in $`\tau-c`. The Lean
kernel decides each sign in exact arithmetic with numbers $`x+y\varphi`. Where a sign changes inside
the range, both cases are followed. The tables are too long to print. They are in the folder
{repoFile "TDCSG/InfiniteOrder"}[`TDCSG/InfiniteOrder`], and the
{repoFile "notes/proofs/infinite-order.md"}[written account] lists the words.
:::

Repeating one element may never end. Walk on a line. Left of $`0` step right by $`1`; right of
$`0` step left by an irrational $`\lambda`. You stay between $`-\lambda` and $`1` and never stand twice on
the same spot. If every step is some number of repetitions of $`g`, then $`g` has infinite order. A few
starting points may fail. A _countable_ set of them, one that fits in a single list, does no harm: an
interval has more points.

:::lemma_ "exchange_lemma" (lean := "TDCSG.orderOf_eq_zero_of_exchange") (uses := "disk_rotation")
Let $`g` be a permutation of the plane, let $`p` and $`V\ne0` be complex numbers, and let
$`\lambda>0` be irrational. Suppose that for all real $`u` outside a countable set:

* if $`-\lambda<u<0`, some power $`g^k` with $`k\ge0` maps $`p+uV` to $`p+(u+1)V`;
* if $`0<u<1`, some power $`g^k` with $`k\ge0` maps $`p+uV` to $`p+(u-\lambda)V`.

The power may depend on $`u`. Then $`g` has infinite order.
:::

:::proof "exchange_lemma"
Let $`X` be the countable set of exceptions together with $`0`. The numbers $`u` for which
$`u+i-j\lambda` lies in $`X` for some integers $`i,j` form a countable set. Choose $`u_0` in the
open interval from $`0` to $`1` outside it. Starting from $`u_0`, add $`1` to a negative number and
subtract $`\lambda` from a positive one. Every number reached lies between $`-\lambda` and $`1` and
is not in $`X`, so the process never stops, and each step is made by a power of $`g`. After $`N`
steps the number is $`u_0+i-j\lambda` with $`i+j=N`. If two of these numbers were equal,
irrationality of $`\lambda` would give the same $`i` and the same $`j`, hence the same $`N`. So
$`p+u_0V` has infinitely many images under the powers of $`g`. If $`g^m` were the identity for some
$`m\ge1`, there would be at most $`m` images.
:::

On the chord let $`\zeta=\exp(2\pi i/5)` and $`E=\zeta-\zeta^2`. Its point with
parameter $`s` is $`(s-1)E`, for $`0\le s\le2`, and the two cuts are at $`s=2-\varphi` and
$`s=4-2\varphi`.

Spell the three words with $`a` and $`b^{-1}` only and compare them with
$`ab^{-1}ab^{-1}\ldots`. Each extra letter finds the point outside its disk.

:::lemma_ "power_words" (uses := "word_action, exchange_lemma")
Let $`r=\sqrt{3+\varphi}` and $`g=ab^{-1}`. In the interiors of the three pieces of the chord, the
three words of {bpref "word_action"}[] act as $`g^7`, $`g^7` and $`g^9`. That is, $`g^7` adds
$`2\varphi-2` to $`s` when $`0<s<4-2\varphi` and $`s\ne2-\varphi`, and $`g^9` subtracts
$`4-2\varphi` from $`s` when $`4-2\varphi<s<2`. Hence $`ab^{-1}` has infinite order.
:::

_(Proved on paper.)_ The last sentence is also in Lean, in {bpref "infinite_order_five"}[].

::::proof "power_words"
Since $`a^5` and $`b^5` are the identity, the three words are
$$`a^3\,b^{-1}\,a^4\,b^{-1},\qquad a\,b^{-4}\,a\,b^{-3},\qquad a\,b^{-4}\,a\,b^{-1}\,a^4\,b^{-1}.`
By {bpref "word_action"}[] each letter of the original words is applied to a point of its own disk.
The same is true for the respelled words, since a turn does not change the distance to its center.

In $`g^7`, $`g^7` and $`g^9` the letters $`a` and $`b^{-1}` alternate. These powers contain the
letters of the three words above, in this order, and further letters: one $`b^{-1}` between any two
consecutive letters $`a`, and one $`a` between any two consecutive letters $`b^{-1}`. We show that
every further letter finds the point outside its disk.

Let $`f(s)` be the squared distance of the point to the center of the further letter, minus $`r^2`.
Before that letter the point has been moved by a fixed rotation or translation of the plane, so $`f`
is a quadratic polynomial in $`s` with leading coefficient $`|E|^2=3-\varphi`. The table gives its
values at the two ends of the piece. The second column lists the letters that have acted before.

:::table +header
*
  * piece and power
  * letters before
  * letter with no effect
  * $`f` at the left end
  * $`f` at the right end
*
  * piece 1, $`g^7`
  * $`a`
  * $`b^{-1}`
  * $`14-8\varphi`
  * $`0`
*
  * piece 1, $`g^7`
  * $`a^2`
  * $`b^{-1}`
  * $`0`
  * $`14-8\varphi`
*
  * piece 1, $`g^7`
  * $`a^3b^{-1}a`
  * $`b^{-1}`
  * $`40-20\varphi`
  * $`10`
*
  * piece 1, $`g^7`
  * $`a^3b^{-1}a^2`
  * $`b^{-1}`
  * $`24-8\varphi`
  * $`2+6\varphi`
*
  * piece 1, $`g^7`
  * $`a^3b^{-1}a^3`
  * $`b^{-1}`
  * $`20-10\varphi`
  * $`6-2\varphi`
*
  * piece 2, $`g^7`
  * $`ab^{-1}`
  * $`a`
  * $`6-2\varphi`
  * $`20-10\varphi`
*
  * piece 2, $`g^7`
  * $`ab^{-2}`
  * $`a`
  * $`2+6\varphi`
  * $`24-8\varphi`
*
  * piece 2, $`g^7`
  * $`ab^{-3}`
  * $`a`
  * $`10`
  * $`40-20\varphi`
*
  * piece 2, $`g^7`
  * $`ab^{-4}ab^{-1}`
  * $`a`
  * $`14-8\varphi`
  * $`0`
*
  * piece 2, $`g^7`
  * $`ab^{-4}ab^{-2}`
  * $`a`
  * $`0`
  * $`14-8\varphi`
*
  * piece 3, $`g^9`
  * $`ab^{-1}`
  * $`a`
  * $`20-10\varphi`
  * $`10`
*
  * piece 3, $`g^9`
  * $`ab^{-2}`
  * $`a`
  * $`24-8\varphi`
  * $`2+6\varphi`
*
  * piece 3, $`g^9`
  * $`ab^{-3}`
  * $`a`
  * $`40-20\varphi`
  * $`6-2\varphi`
*
  * piece 3, $`g^9`
  * $`ab^{-4}ab^{-1}a`
  * $`b^{-1}`
  * $`6-2\varphi`
  * $`40-20\varphi`
*
  * piece 3, $`g^9`
  * $`ab^{-4}ab^{-1}a^2`
  * $`b^{-1}`
  * $`2+6\varphi`
  * $`24-8\varphi`
*
  * piece 3, $`g^9`
  * $`ab^{-4}ab^{-1}a^3`
  * $`b^{-1}`
  * $`10`
  * $`20-10\varphi`
:::

In four rows an end value is $`0`. There $`f(s)` is, in the order of the table,
$$`(3-\varphi)(s-2+\varphi)(s-2),\qquad(3-\varphi)\,s\,(s+\varphi),`
$$`(3-\varphi)(s-4+2\varphi)(s-4+\varphi),\qquad(3-\varphi)(s-2+\varphi)(s-2+2\varphi),`
and each of these is positive inside its piece. In the other rows both end values are at least
$`6-2\varphi>2.7`. On an interval of length $`\ell` a quadratic polynomial with leading coefficient
$`3-\varphi` is at least the smaller end value minus $`(3-\varphi)\ell^2/4`. The pieces have length
at most $`2\varphi-2`, so this subtracts less than $`0.6`, and $`f>0`.

So the further letters do nothing, and the powers of $`g` act as stated. Apply
{bpref "exchange_lemma"}[] with $`p=(3-2\varphi)E`, which is the point $`s=4-2\varphi`, with
$`V=(2\varphi-2)E` and with $`\lambda=(4-2\varphi)/(2\varphi-2)=\varphi-1`, which is irrational. The
only exception is the point $`s=2-\varphi`.
::::

*Other orders.* A turn by a fifth is two turns by a tenth.

:::theorem "infinite_order_orders" (lean := "TDCSG.InfiniteOrder.Statements.GG_le_of_dvd, TDCSG.InfiniteOrder.Statements.exists_of_dvd, TDCSG.InfiniteOrder.Statements.orderOf_ten, TDCSG.InfiniteOrder.Statements.exists_eight, TDCSG.InfiniteOrder.Statements.exists_ten, TDCSG.InfiniteOrder.Statements.exists_twelve, TDCSG.InfiniteOrder.Statements.exists_of_five_dvd") (uses := "infinite_order_five, exchange_lemma, generated_by_two")
If $`n\ge1` and $`m` divides $`n`, then $`GG_m(r)` is contained in $`GG_n(r)` for every $`r`. The
group $`GG_n(r)` contains an element of infinite order in each of these cases:

* $`5` divides $`n` and $`r\ge\sqrt{3+\varphi}`;
* $`8` divides $`n` and $`r\ge1.91`;
* $`10` divides $`n` and $`r\ge1.72`, or $`r=\sqrt{4-\varphi}`;
* $`12` divides $`n` and $`r\ge1.7`.

At the critical radius $`\sqrt{4-\varphi}` of order 10 the element $`a^3b` has infinite order. If
$`5` divides both $`n_1` and $`n_2`, then $`GG_{n_1,n_2}(r,r)` contains an element of infinite order
for every $`r\ge\sqrt{3+\varphi}`.
:::

:::proof "infinite_order_orders"
A turn by $`2\pi/m` is the $`(n/m)`th power of the turn by $`2\pi/n` of the same disk, so both
generators of $`GG_m(r)` lie in $`GG_n(r)`. In the same way $`GG_5(r)` is contained in
$`GG_{n_1,n_2}(r,r)` when $`5` divides both orders. With {bpref "infinite_order_five"}[] this proves
the first case and the last sentence, and it reduces the others to $`n=8`, $`10` and $`12`. For
these three orders there are explicit words whose powers exchange two intervals as in
{bpref "exchange_lemma"}[]. *This part is proved by computation inside Lean*, by the same kind of
table as for order 5, with exact arithmetic in $`x+y\sqrt2`, $`x+y\varphi` and $`x+y\sqrt3`. The
words are listed in the {repoFile "notes/proofs/infinite-order.md"}[written account].
:::

*Large disks.* From close by, the rim of a very large disk is almost a straight line. Combine small shifts with a
turn that acts only on its inner side. Points then move one way inside and the other way outside: two
intervals are exchanged.

:::theorem "infinite_order_large" (lean := "TDCSG.InfiniteOrder.Statements.exists_radius_iff, TDCSG.InfiniteOrder.Statements.exists_radius_of_gcd") (uses := "exchange_lemma, crystallographic, infinite_order_five")
Let $`n\ge1`. If $`n` is not $`1,2,3,4` or $`6`, there is a radius $`r_0` such that $`GG_n(r)`
contains an element of infinite order for every $`r\ge r_0`. If $`n` is one of these five numbers,
no radius has such an element. If the greatest common divisor of $`n_1,n_2\ge1` is not $`1,2,3,4` or
$`6`, the same holds for $`GG_{n_1,n_2}(r,r)` with $`r` large.
:::

The sentence on the five orders is {bpref "crystallographic"}[] (in Lean `TDCSG.finite_GG`), since a finite group
has no element of infinite order.

:::proof "infinite_order_large"
For $`n\in\{1,2,3,4,6\}` all groups are finite ({bpref "crystallographic"}[]). For $`n=5` use
{bpref "infinite_order_five"}[]. Let $`n\ge7`.

Put $`\zeta=\exp(2\pi i/n)`, $`\kappa=\cos(2\pi/n)`, $`\delta=1-\kappa` and $`\lambda=2+2\kappa`.
Then $`1/2<\kappa<1` and $`3<\lambda<4`. Since $`2\kappa` is an algebraic integer with
$`1<2\kappa<2`, it is irrational, and so is $`\lambda`. Write $`\operatorname{Re}` for the real
part. Write the points of the plane as $`-1+P`. Then $`a` is $`P\mapsto\zeta^{-1}P` if $`|P|\le r`,
and $`b` is $`P\mapsto2+\zeta^{-1}(P-2)` if $`|P-2|\le r`; otherwise they fix the point.

*Two estimates.* Let $`|e|=1` and $`|o|\le K`. Then
$$`|re+o|^2=r^2+2r\operatorname{Re}(\bar e\,o)+|o|^2.`
(i) If $`\operatorname{Re}(\bar e\,o)\le-(d+\eta)` with $`d\ge0` and $`\eta>0`, then
$`|re+o|\le r-d` as soon as $`r\ge d` and $`2\eta r\ge K^2`. (ii) If
$`\operatorname{Re}(\bar e\,o)>0`, then $`|re+o|>r`.

*Shifts far inside.* Call a complex number $`w` _deep_ if there is $`D` such that for every $`r`
some element of $`GG_n(r)` maps $`P` to $`P+w` whenever $`|P|\le r-D`. Sums and negatives of deep
numbers are deep, and so are $`\zeta w` and $`\zeta^{-1}w` if $`w` is, by conjugation with $`a`; in
each case $`D` is enlarged. The word $`a^{-1}b` shows that $`2(1-\zeta^{-1})` is deep. Hence
$`2(1-\zeta)x` is deep for every $`x\in\mathbb Z[\zeta]`.

*The step inward.* Let $`\iota=b^3a^{-3}` and $`\xi=2(\zeta^3-1)`. If $`|P-2|\le r` and
$`|P+\xi|\le r`, then $`b^3` maps $`P` to $`2+\zeta^{-3}(P-2)=\zeta^{-3}(P+\xi)`, and $`\iota` maps
$`P` to $`P+\xi`. For $`e=\zeta^{-1}`, $`1`, $`\zeta` the number $`\operatorname{Re}(\bar e\,\xi)`
is respectively
$$`-2\delta(8\kappa^3+8\kappa^2-1),\qquad-2\delta(1+2\kappa)^2,\qquad-2\delta(1+2\kappa),`
so it is at most $`-2\delta`; also $`\operatorname{Re}e\ge\kappa>\delta`. Let $`P=re+o` with
$`|o|\le K` and $`\operatorname{Re}(\bar e\,o)\le\delta`. Then
$`\operatorname{Re}(\bar e(o-2))\le\delta-2\kappa<-\delta` and
$`\operatorname{Re}(\bar e(o+\xi))\le-\delta`. By (i), $`\iota` maps $`P` to $`P+\xi` if
$`2\delta r\ge(K+4)^2`. The offset $`o+\xi` satisfies the same condition on its real part. So
$`\iota^N` maps $`P` to $`P+N\xi` if $`r` is large, depending on $`K` and $`N`.

*Shifts at the rim.* Let $`w` be deep, with constant $`D`, and let $`K` be given. We claim that for
all large $`r` some element of $`GG_n(r)` maps $`re+o` to $`re+o+w` for each of the three values
$`e=\zeta^{-1},1,\zeta` and all $`o` with
$$`|o|\le K,\qquad|o+w|\le K,\qquad\operatorname{Re}(\bar e\,o)\le\delta,\qquad\operatorname{Re}(\bar e(o+w))\le\delta.`
Choose $`N` with $`2\delta N\ge\delta+D+1`. Then $`\iota^N` takes the point to $`re+o+N\xi`, where
$`\operatorname{Re}(\bar e(o+N\xi))\le-(D+1)`. By (i) this point satisfies $`|P|\le r-D` for large
$`r`, so the element belonging to $`w` adds $`w`. Finally $`\iota^{-N}` removes $`N\xi`, by the step
inward for the offset $`o+w`.

*The word.* Let $`\epsilon=(2\kappa-1)^j` with $`j` so large that $`100\epsilon\le\delta`. As
$`2\kappa=\zeta+\zeta^{-1}`, this is a positive number in $`\mathbb Z[\zeta]`. Put
$$`V=2(1-\zeta)\epsilon(\zeta^2-\zeta),\qquad u_1=-2(1-\zeta)\epsilon(\zeta^2+\lambda),`
$$`u_2=2(1-\zeta)\epsilon(\zeta+\lambda),\qquad u_3=(1-\lambda)V-\zeta^2\xi.`
These numbers are deep, because $`\xi=-2(1-\zeta)(1+\zeta+\zeta^2)`. Let $`\tau_1,\tau_2,\tau_3` be
the shifts at the rim for $`u_1,u_2,u_3`, with $`K=8`, and
$$`g=a\,\tau_1\,a\,\tau_2\,a^2\,\iota\,a^{-2}\,\tau_3.`
With $`\gamma=\operatorname{Re}(\zeta^{-1}V)`, direct computation gives
$$`\zeta^{-1}u_1+u_2=\lambda\zeta^{-2}V,\qquad u_1+u_2=-V,\qquad\gamma=4\epsilon\kappa\delta>0,`
$$`\operatorname{Re}u_1=-2\epsilon\delta(1+2\kappa)^2<0,\qquad\operatorname{Re}(\zeta^{-1}u_1)=2\epsilon\delta>0.`
Moreover $`|V|\le8\epsilon` and $`|u_1|\le20\epsilon`. All offsets below that do not contain $`\xi`
have absolute value at most $`52\epsilon<\delta`, so they satisfy the conditions for the shifts at
the rim.

*The exchange.* We show that for large $`r` the element $`g` maps $`r\zeta+tV` to $`r\zeta+(t+1)V`
if $`-\lambda<t<0`, and to $`r\zeta+(t-\lambda)V` if $`0<t<1`. Then {bpref "exchange_lemma"}[]
finishes the proof.

Let $`-\lambda<t<0`. Then $`|r\zeta+tV|^2-r^2=t(2r\gamma+t|V|^2)\le0` if $`2r\gamma\ge4|V|^2`. So
the first $`a` acts, and gives $`r+t\zeta^{-1}V`. Now $`\tau_1` gives $`r+o` with
$`o=t\zeta^{-1}V+u_1`, and $`\operatorname{Re}o\le\operatorname{Re}u_1<0`, a bound that does not
depend on $`t` or $`r`. By (i) the second $`a` acts for large $`r`, and gives
$`r\zeta^{-1}+\zeta^{-1}o`. By the identities above, $`\tau_2` gives $`r\zeta^{-1}+t'\zeta^{-2}V`
with $`t'=t+\lambda>0`. Here $`\operatorname{Re}(\zeta t'\zeta^{-2}V)=t'\gamma>0`. By (ii) the point
is outside, and $`a^2` fixes it.

Let $`0<t<1`. Since $`\operatorname{Re}(\zeta^{-1}tV)=t\gamma>0`, the first $`a` fixes the point.
Now $`\tau_1` gives $`r\zeta+tV+u_1`, and $`\operatorname{Re}(\zeta^{-1}(tV+u_1))>0`, so the second
$`a` also fixes it. Then $`\tau_2` gives $`r\zeta+t'V` with $`t'=t-1<0`. As in the first case this
point is in the disk. So $`a^2` acts and gives $`r\zeta^{-1}+t'\zeta^{-2}V`.

In both cases we have reached $`r\zeta^{-1}+t'\zeta^{-2}V` with $`|t'|\le4`. The step inward adds
$`\xi`. The result is $`\zeta^{-2}Q` with $`Q=r\zeta+t'V+\zeta^2\xi`, and
$`\operatorname{Re}(\zeta^{-1}(t'V+\zeta^2\xi))=t'\gamma+\operatorname{Re}(\zeta\xi)\le\delta-2\delta`.
So $`|Q|\le r` for large $`r`, and $`a^{-2}` gives $`Q`. Finally $`\tau_3` gives
$`r\zeta+(t'+1-\lambda)V`. This is $`r\zeta+(t+1)V` in the first case and $`r\zeta+(t-\lambda)V` in
the second. There are finitely many lower bounds on $`r`, so one $`r_0` satisfies them all.

*Two orders.* Let $`d` be the greatest common divisor of $`n_1` and $`n_2`. The turn by $`2\pi/d` is
a power of each of the two turns, so $`GG_d(r)` is contained in $`GG_{n_1,n_2}(r,r)`, and the case
of equal orders applies to $`d`.
:::

# Points that join up

%%%
tag := "known-percolation"
number := false
-- Film: chapter 8, small film "Percolation" (notes/storyboards.md, Chapter 8). It stands after the
-- example with six points: points of the window are joined when (z+w)^n = 1, and a cluster grows
-- with the radius. No existing figure shows this.
%%%

The whole question can be asked without any turning. Take the closed disk of radius $`r/2` about $`0`, the
window of {ref "centers"}[Chapter 3] seen from the point. Join two of its points $`z` and $`w` when
$$`(z+w)^n=1,`
that is, when their sum is a corner of the regular $`n`-gon with center $`0` and one corner at $`1`. All
points that can be reached from a starting point along the joins form its _cluster_.

*Example.* Take $`n=5`, $`r=2.13` and the point $`0.93`. It is joined only to $`1-0.93=0.07`, and that
point to four more, which have no other partners. They stand for the six centers of
{ref "centers"}[Chapter 3]: a left center $`c` gives $`x-c`, a right center $`c` gives $`c-x`. So
$`0` gives $`0.93` and $`1` gives $`0.07`.

A turn only changes how the other disk sees the point. Passing from one view to the other is one
join.

:::theorem "percolation" (lean := "TDCSG.CriticalRadius.SwitchAdj, TDCSG.CriticalRadius.switchCluster, TDCSG.CriticalRadius.FoldedWalk.physical, TDCSG.CriticalRadius.infinite_orbit_physical_iff, TDCSG.CriticalRadius.infinite_GG_iff_exists_infinite_switchCluster") (uses := "group_orbit, matching_order_attainment")
Let $`n\ge1`, let $`r` be real and $`|x|\le r/2`. The orbit of $`2x-1` under $`GG_n(r)` is infinite
if and only if the cluster of $`x` in the disk of radius $`r/2` is infinite. Consequently $`GG_n(r)`
is infinite if and only if some cluster is infinite.
:::

:::proof "percolation"
If $`r<0` there is no such $`x`, and both generators are the identity. Let $`r\ge0`, let $`\mu` be
the set of the $`n`th roots of unity, $`C` the cluster of $`x` and $`O` the orbit of $`2x-1`.

*The orbit is not much larger than the cluster.* Let $`S` be the set of all points $`2uy-1` and
$`-(2uy-1)` with $`u\in\mu` and $`y\in C`. We show that $`a` and $`b` map $`S` into itself. The
point $`2uy-1` is at distance $`2|y|\le r` from $`-1`, so it lies in the left disk, and $`a` changes
only $`u`. Put $`y'=u^{-1}-y`. Then $`2uy-1=-(2uy'-1)`, so its distance from $`1` is $`2|y'|`, and
it lies in the right disk exactly when $`|y'|\le r/2`. In that case $`y'` is joined to $`y`, so
$`y'\in C`, and $`b` turns $`-(2uy'-1)` about $`1`, which again changes only $`u`. The points with
the other sign follow by exchanging the two disks. So $`S` contains $`O`, and $`|O|\le2n|C|`.

*The cluster is not much larger than the orbit.* Let $`y` and $`y'` be joined, $`y+y'=\omega\in\mu`.
Some power of $`a` takes $`2y-1` to $`2\omega^{-1}y-1=-(2\omega^{-1}y'-1)`, and some power of $`b`
takes this to $`-(2y'-1)`. The half-turn $`z\mapsto-z` exchanges $`a` and $`b`, so it maps orbits to
orbits. Hence if $`2y-1` lies in $`O` or in $`-O`, so does $`2y'-1`. Following the joins from $`x`
gives $`|C|\le2|O|`.

*The group.* By {bpref "matching_order_attainment"}[] the group is infinite if and only if some
orbit is. An infinite orbit starts in one of the two disks, and by the half-turn we may take the
left one, whose points are the points $`2x-1` with $`|x|\le r/2`.
:::

So at $`r=r_c(n)` the first infinite cluster appears. Physicists call this _percolation_. Their joins
are usually random; ours are not.

A set is _dense_ in the plane if it has points in every
disk, however small. For $`n=5` and $`n\ge7` an example is $`\mathbb Z[\zeta]`, $`\zeta=\exp(2\pi i/n)`,
the set of all sums of corners of the $`n`-gon, each added or subtracted as often as we like.

Give an infinite walk a little more room, and a nearby starting point can copy all its steps.

:::theorem "percolation_everywhere" (lean := "TDCSG.CriticalRadius.finite_switchCluster_of_lt_criticalRadius, TDCSG.CriticalRadius.exists_mem_infinite_switchCluster_of_dense, TDCSG.CriticalRadius.exists_infinite_switchCluster_add_adjoin") (uses := "percolation, matching_order_attainment, critical_radius_def")
Let $`n=5` or $`n\ge7`. If $`r<r_c(n)`, every cluster in the disk of radius $`r/2` is finite. If
$`r>r_c(n)`, every dense set of points of the plane contains a point with an infinite cluster. In
particular, for every $`x`, so does the set of all points $`x+v` with $`v\in\mathbb Z[\zeta]`,
$`\zeta=\exp(2\pi i/n)`.
:::

:::proof "percolation_everywhere"
Below $`r_c(n)` the group is finite, so all orbits are finite, and {bpref "percolation"}[] applies.
Let $`r>r_c(n)`. At the critical radius the group is infinite
({bpref "matching_order_attainment"}[]), so some $`x` has an infinite cluster in the disk of radius
$`r_c(n)/2`. Let $`y` satisfy $`|y-x|\le(r-r_c(n))/2`. A walk
$`x,\ \omega_1-x,\ \omega_2-\omega_1+x,\ldots` in the smaller disk gives the walk
$`y,\ \omega_1-y,\ \omega_2-\omega_1+y,\ldots`. Its points differ from those of the first by $`y-x`
or $`x-y`, so it stays in the disk of radius $`r/2`. Infinitely many points are reached, so the
cluster of $`y` is infinite. A dense set contains such a $`y`.

It remains to see that $`\mathbb Z[\zeta]` is dense. It is a subgroup of the plane that is carried
to itself by a rotation of order $`n`. By the crystallographic restriction it is not discrete, since
$`n=5` or $`n\ge7`. So its closure contains a line through $`0`, and with it the images of that line
under the rotation. Two different lines through $`0` span the plane.
:::

What if joins ask for differences instead?

:::theorem "difference_rule" (lean := "TDCSG.CriticalRadius.exists_infinite_normalizedWalk_iff_even, TDCSG.CriticalRadius.exists_infinite_normalizedWalk_iff_odd, TDCSG.CriticalRadius.finite_GG_five_and_exists_infinite_normalizedWalk") (uses := "percolation, normalized_walk, critical_radius_five, other_exact")
Let $`n\ge1`, and join two points of the disk of radius $`r/2` when their difference, in one order
or the other, is an $`n`th root of unity. For even $`n` there is an infinite cluster if and only if
$`GG_n(r)` is infinite. For odd $`n` there is one if and only if $`GG_{2n}(r)` is infinite. For
example, for $`\sqrt{4-\varphi}\le r<\sqrt{3+\varphi}` the group $`GG_5(r)` is finite, but the rule
with differences has an infinite cluster.
:::

:::proof "difference_rule"
Let $`n` be even, so that $`-1` is an $`n`th root of unity. Negate every second point of a walk in
which consecutive points have a difference that is a root of unity. Then consecutive points have a
sum that is a root of unity, and conversely. So the cluster of a point under either rule is
contained in $`C\cup(-C)`, where $`C` is its cluster under the other rule, and one is infinite if
and only if the other is. Apply {bpref "percolation"}[]. Let $`n` be odd. The $`n`th roots of unity
and their negatives together are the $`2n`th roots of unity, so the rule for $`n` is the rule for
the even order $`2n`. For $`n=5` that order is $`10`, and the critical radii of the orders $`5` and
$`10` give the example ({bpref "critical_radius_five"}[], {bpref "other_exact"}[]).
:::

# Turning by a seventh

%%%
tag := "known-seven"
number := false
%%%

For order 7 we have only two bounds.

First the lower bound. If the group were infinite at radius $`1.621`, some point on a rim would
have infinitely many places. By symmetry a short arc suffices. A computer cuts it into 61 pieces and lists
all places that each piece can reach. All the lists end.

Now the upper bound. At radius $`1.623576\ldots` some word moves the points of a tiny disk as the
turn $`b` moves a full-size disk, only shrunk and turned. A finite orbit could not contain a smaller copy
of itself.

:::theorem "seven_bounds" (lean := "TDCSG.Seven.frontier_lt_criticalRadius, TDCSG.CriticalRadius.RotationCentres.seven_upper, TDCSG.CriticalRadius.RotationCentres.seven_zero") (uses := "critical_radius_def, matching_order_attainment, infinite_of_orbit")
The critical radius of order seven satisfies $`1.621<r_c(7)\le1.623576155884372`. At the upper end
the orbit of $`0` is infinite.
:::

:::proof "seven_bounds"
Both halves rest on tables that are too large to print and that the Lean kernel has checked. We give
the argument around them.

*Lower bound.* Let $`r=1.621` and suppose $`r_c(7)\le r`. At the critical radius some point of one
of the two boundary circles has an infinite orbit
(`TDCSG.exists_infinite_orbit_on_boundary_criticalRadius`). Move this point radially by $`r-r_c(7)`,
onto the circle of radius $`r`. As in the proof of {bpref "percolation_everywhere"}[], the new point
can copy every step, and its orbit is infinite at radius $`r`. In the language of clusters: some
point $`v` with $`|v|=r/2` has an infinite cluster. Turning by a seventh and reflecting do not
change this, so we may assume that $`v` has argument between $`0` and $`\pi/7`. This arc is divided
into 61 pieces. For each piece there is a finite table of maps $`z\mapsto\pm z+d`, where $`d` is an
integer combination of seventh roots of unity. The table is closed under every step that any point
of the piece can make, and one of its rows gives the point $`v`. A step may be left out only when an
inequality between integers shows that it leaves the disk for the whole piece. For 26 pieces the
table is made for that piece alone, and its first row is the identity. The other 35 pieces share
three tables, which are evaluated at a point $`w` that some row carries to $`v`. The tables have
21,027 rows in total, and the kernel checks every row. So all clusters from the arc are finite, a
contradiction.

*Upper bound.* Let $`s_0=1.623576155884372` and $`s_1=1.623576156`, and write $`a_*`, $`b_*` for the
two turns at the slightly larger radius $`s_1`. The computation finds an element $`g\in GG_7(s_0)`
and an algebraic number $`C` with $`0<|C|<1` such that
$$`g(Cz)=C\,b_*(z)\qquad\text{whenever }|z-1|\le s_1.`
The element $`g` is built from two words of tens of thousands of letters. Lean checks them with
integers and explicit error bounds. The map $`g'(z)=-g(-z)` also lies in $`GG_7(s_0)`, because the
half-turn exchanges the two generators, and $`g'(Cz)=C\,a_*(z)` whenever $`|z+1|\le s_1`. Let $`O_s`
be the orbit of $`0` at radius $`s`. Each move made at radius $`s_1` can be copied, shrunk by $`C`,
at radius $`s_0`; and larger disks keep every place. Hence
$$`C\,O_{s_1}\subset O_{s_0}\subset O_{s_1}.`
If $`O_{s_0}` were finite, then $`|O_{s_1}|\le|O_{s_0}|`, so the three sets would have the same
size, and $`O_{s_1}=O_{s_0}=F` with $`CF=F`. As $`|C|<1`, a finite set $`F` with $`CF=F` is
$`\{0\}`. But $`0` is moved. So $`O_{s_0}` is infinite.

The accounts of the two computations are the notes
{repoFile "notes/proofs/seven-frontier.md"}[on the lower bound] and
{repoFile "notes/proofs/critical-rotation-centres.md"}[on the upper bound].
:::

On 3 October 2022 T. Rokicki posted a computation for the point $`0`
([page 13 of the thread](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).
_(Known. Numerical.)_ At radius $`1.62357411063` its orbit ends, with 37,238,893,877 points in the
part common to both disks (he counted only there); at $`1.623575` he had found more than
$`2.5\cdot10^{11}` such points and the search was still running. Other points may be infinite
earlier.

# Why walls do not settle seven

%%%
tag := "known-barrier"
number := false
%%%

For orders 5, 8, 10 and 12, counters have walls right up to the critical radius
({ref "walls-again"}[Chapter 7]). Why not for order 7?

Let $`d(n)` count the numbers from $`1` to $`n` that share no factor with $`n`. So many whole numbers are
needed to name a center. For $`n=5,8,10,12` it is $`4`: the position in the plane uses up two and leaves
two. For all other orders with infinite groups it is at least $`6`, too much freedom.

To be exact, unfold the graph of {ref "known-percolation"}[Points that join up]. Its vertices are the
pairs $`(c,v)` with $`c=\pm1` and $`|v|\le R`, where $`R=r/2`. Join $`(-1,v)` to
$`(1,v-\omega)` for every $`n`th root of unity $`\omega` for which both are vertices. Reading $`(-1,v)` as
$`v` and $`(1,v)` as $`-v` gives back the clusters. Let $`L=\mathbb Z[\zeta]`. Along a walk $`v` stays in
one class $`x+L`, all $`x+w` with $`w\in L`.

* A _counter_ is a rule $`\ell` that gives every $`w\in L` a whole number, with
  $`\ell(w+w')=\ell(w)+\ell(w')`, and takes every whole number as a value. A vertex $`(c,v)` with
  $`v\in x+L` has height $`\ell(v-x)`.
* A _dead end_ is a vertex with at most one neighbor. One _round_ deletes all dead ends of the graph at
  once; the next deletes those that then appear.

:::theorem "no_single_counter" (uses := "percolation, matching_order_attainment")
Let $`d(n)\ge6`, let $`\ell` be a counter, and let $`m,M\ge0` be whole numbers. There is
$`R'<r_c(n)/2` such that the following holds for $`R'<R\le r_c(n)/2`, for every $`x`, for every real
function $`f` on the vertices with $`|f|\le M`, and for every real $`t`. Among the vertices with
$`v\in x+L`, some edge that survives $`m` rounds has $`\ell+f\le t` at one end and $`\ell+f>t` at
the other.
:::

_(Proved on paper.)_ So near the critical radius of order 7 one counter has no walls,
even after a bounded adjustment and $`m` rounds. Several counters together are not excluded.

:::proof "no_single_counter"
*The points of one height are dense.* We show that the kernel of $`\ell`, the set of $`v\in L` with
$`\ell(v)=0`, is dense in the plane. Otherwise its closure is a proper closed subgroup of the plane,
and there is a nonzero real-linear map $`\chi` from $`\mathbb C` to $`\mathbb R` that takes
whole-number values on the kernel. The quotient of $`L` by the kernel is $`\mathbb Z`, so the group
$`\chi(L)` has rank at most $`2`. The field $`\mathbb Q(\zeta)` has dimension $`d(n)` over
$`\mathbb Q`, so the kernel $`W` of $`\chi` in this field has dimension at least $`d(n)-2`. Let
$`w\ne0` be in $`W`. As $`W` lies on one real line through $`0`, the set $`w^{-1}W` consists of real
numbers in $`\mathbb Q(\zeta)`. These form a field of dimension $`d(n)/2`. Hence
$`d(n)-2\le d(n)/2`, that is $`d(n)\le4`, against the assumption.

Consequently the points of $`x+L` of any given height are dense as well. So a path of the graph
inside the open disk of radius $`R` can be shifted by an arbitrarily small amount, so that it stays
in this disk, has its points in $`x+L`, and has a prescribed height at a prescribed vertex.

*Below the critical radius components have no common size bound.* Put $`R_c=r_c(n)/2`. At $`R_c`
some component $`C` is infinite, by {bpref "matching_order_attainment"}[] and
{bpref "percolation"}[]: each point of the window is read from two vertices, so a component is
infinite if and only if its cluster is. Suppose that all components for all $`R<R_c` have at most $`N` vertices.
Let $`P` be a connected set of $`N+1` vertices of $`C`. The smallest disk that contains the points
$`v` of $`P` has radius $`R_c`, since otherwise $`P` could be shifted into a smaller disk about
$`0`. The smallest disk is unique, so its center is $`0`. So $`P` is determined by its shape up to
shifts. There are finitely many shapes, hence finitely many sets $`P`. But every vertex of $`C` lies
in some $`P`, and $`C` is infinite, a contradiction.

*Large components spread in height.* The functionals $`v\mapsto\ell(\zeta^kv)` span the dual space
of $`\mathbb Q(\zeta)` over $`\mathbb Q`, because their span is a nonzero
$`\mathbb Q(\zeta)`-subspace of a space that has dimension one over $`\mathbb Q(\zeta)`. So for each
$`B` only finitely many $`v\in L` have $`|\ell(\zeta^kv)|\le B` for all $`k`. By the previous step
there are $`R<R_c` and a component at $`R` with two vertices whose points differ by some $`v` not
among these. After a rotation by a power of $`\zeta`, which is a symmetry of the graph, their
heights differ by more than $`B`. Join them by a path without repeated vertices. Choose $`R'` with
$`R<R'<R_c`. The path lies in the open disk of radius $`R'`.

*Crossing the level.* Take $`B=2m\max|\ell(\omega)|+2M+1`, the maximum over the $`n`th roots of
unity $`\omega`. Drop the first $`m` and the last $`m` vertices of the path. What remains survives
$`m` rounds in any graph that contains the whole path, and the heights of its ends differ by a whole
number $`D>2M+1`. Orient the path so that the height increases by $`D`. Since $`D-2M>1`, there is an
integer $`h` with $`t-D+M<h\le t-M`. Shift the whole path as in the first step so that the shortened
part begins at height $`h`. There $`\ell+f\le h+M\le t`, and at the other end $`\ell+f\ge h+D-M>t`.
So some edge in between has $`\ell+f\le t` at one end and $`\ell+f>t` at the other.
:::

# Many small turns

%%%
tag := "known-large"
number := false
%%%

At radius $`1` the disks first touch. How close to it does $`r_c(n)` come?

The number $`g(n)` is the distance from $`a(0)` to the center $`1`. Below it,
$`a` and $`b` cannot both keep a point of the lens in the lens. So the moves there follow one another like
beads on a string, which must end or close.

:::theorem "large_order_lower" (lean := "TDCSG.norm_two_sub_exp_le_criticalRadius, TDCSG.criticalRadius_eq_norm_two_sub_exp_iff") (uses := "critical_radius_def, matching_order_attainment")
Put $`q=\exp(-2\pi i/n)` and $`g(n)=|2-q|=\sqrt{5-4\cos(2\pi/n)}`. For $`n=5` and every $`n\ge7` we
have $`r_c(n)\ge g(n)`. Equality holds if and only if $`0` has an infinite orbit at the radius
$`g(n)`.
:::

:::proof "large_order_lower"
Let $`r<g=g(n)`. We show that every orbit $`O` is finite. Then the group is finite by
{bpref "matching_order_attainment"}[], and $`r_c(n)\ge g` follows.

Let $`\hat a(z)=-1+q(z+1)` and $`\hat b(z)=1+q(z-1)` be the rotations of the whole plane, and let
$`\Lambda` be the lens, the common part of the two closed disks. Since $`\cos(2\pi/n)>1/4`, we have
$`g<2`, so neither center lies in $`\Lambda`.

*One forward move at most.* For every $`z` we have $`\hat a(z)-1=qz-(2-q)` and
$`\hat b(z)+1=qz+(2-q)`, so
$$`|\hat a(z)-1|^2+|\hat b(z)+1|^2=2|z|^2+2g^2>2r^2.`
Hence for $`z\in\Lambda` at most one of $`\hat a(z)`, $`\hat b(z)` lies in $`\Lambda`. The same
holds for the inverse rotations, with $`\bar q` in place of $`q`.

*Reduction to the lens.* Join $`z,z'\in O\cap\Lambda` if $`z'=\hat a(z)` or $`z'=\hat b(z)`. The
points of a circle about $`-1` that lie in the right disk form an arc that is symmetric about the
real axis. So the points of $`\Lambda` among the $`n` turns of one point about $`-1` are
consecutive, and any two of them are connected by joins inside $`\Lambda`. The same holds for the
other center. A route passes from one disk to the other inside $`\Lambda`, so the graph on
$`O\cap\Lambda` is connected. By the first step every vertex has at most one join going out and one
coming in. If $`O` has no point in $`\Lambda`, it has at most $`n` points. Otherwise every point of
$`O` outside $`\Lambda` is a turn of a point of $`O\cap\Lambda` about one center. So if $`O` is
infinite, then $`O\cap\Lambda` is infinite, and the graph contains an infinite forward or backward
path of distinct points. Reflection in the real axis inverts both rotations, so we may assume that
it is a forward path $`z_0,z_1,z_2,\ldots`.

*There is no infinite path.* Let $`A` be the set of $`z\in\Lambda` with $`\hat a(z)\in\Lambda`, and
$`B` the set of $`z\in\Lambda` with $`\hat b(z)\in\Lambda`. Both are compact, and they are disjoint.
Choose $`\delta>0` smaller than their distance if both are nonempty, and $`\delta=1` otherwise. The
path is bounded, so there are $`i<j` with $`i\equiv j\pmod n` and $`|z_i-z_j|<\delta`. The two
points lie in the same one of the sets $`A`, $`B`, so the same rotation is applied to both, and
their difference is only multiplied by $`q`. By induction $`z_{j+k}-z_{i+k}=q^k(z_j-z_i)` for all
$`k\ge0`. Put $`N=j-i`, a multiple of $`n`. Then $`z_{i+kN}=z_i+k(z_j-z_i)` for all $`k`, which is
unbounded. This is a contradiction.

*Equality.* If $`0` has an infinite orbit at $`g`, then $`r_c(n)\le g`. Conversely let $`r_c(n)=g`.
Then the group at $`g` is infinite. Let $`K` be the set of points of the lens with an infinite
orbit. It is not empty, since an orbit without points in the lens has at most $`n` points, and it is
compact, because the points with an infinite orbit form a closed set
(`TDCSG.isClosed_setOf_infinite_orbit`). If some $`z\in K` has two forward moves inside the lens,
the identity above gives $`2|z|^2+2g^2\le2g^2`, so $`z=0`, and $`0` has an infinite orbit. The same
holds for two backward moves. If no point of $`K` has two forward or two backward moves, the
argument above applies with $`K` in place of $`\Lambda` in the definition of $`A` and $`B`, and
gives a contradiction.
:::

For large $`n` this bound is nearly reached. Two short words shift the points near $`0` along one
line, by two lengths with an irrational ratio. So a point can wander on a short segment and never repeat.

:::theorem "large_order_upper" (lean := "TDCSG.CriticalRadius.infinite_orbit_zero_upper_bound, TDCSG.CriticalRadius.criticalRadius_le_norm_two_sub_exp_add") (uses := "critical_radius_def, infinite_of_orbit")
Let $`n\ge25` and $`t=|1-q|=2\sin(\pi/n)`. At the radius $`g(n)+272\,t^4` the orbit of $`0` is
infinite. In particular $`r_c(n)\le g(n)+272\,t^4`.
:::

:::proof "large_order_upper"
For $`c=\pm1` consider the _block_ that turns once about $`c`, twice about $`-c`, and once more
about $`c`. If all four turns act, it maps
$$`z\mapsto q^4z-c\,\kappa,\qquad\kappa=(q^2-1)(1-q)^2=q^4-2q^3+2q-1.`

*The size of the shift.* Put $`\theta=2\pi/n`. Then $`q^2-1=-2i\sin\theta\,q` and $`(1-q)^2=-t^2q`,
so $`\kappa=2i\,t^2\sin\theta\,q^2`. Since $`|\sin\theta|=|q^2-1|/2\le t` and $`|\sin2\theta|\le2t`,
we get
$$`|\kappa|\le2t^3,\qquad|\operatorname{Re}\kappa|\le4t^4.`

*Up to four blocks from* $`0`. After $`k` blocks with signs $`c_1,\ldots,c_k` the point is the sum
of the terms $`-c_i\,q^{4(k-i)}\kappa`. As $`|q^{4m}-1|\le4mt`, each term with $`m=k-i` has real
part at most $`(4+8m)t^4` in absolute value. So after three blocks at most $`|z|\le6t^3` and
$`|\operatorname{Re}z|\le36t^4`, and after four blocks $`|z|\le8t^3` and
$`|\operatorname{Re}z|\le64t^4`.

*The disks that are needed.* A block that starts at $`z` and ends at $`z'` asks three questions:
whether $`|z-c|`, $`|qz+c(2-q)|` and $`|z'-c|` are at most the radius. (The second turn about $`-c`
asks the same question as the first.) Here
$$`|qz+c(2-q)|^2=g(n)^2+2c\operatorname{Re}\big(z(2q-1)\big)+|z|^2.`
Since $`|(2q-1)-1|=2t`, for $`|z|\le6t^3` and $`|\operatorname{Re}z|\le36t^4` this is at most
$`g(n)^2+96t^4+36t^6`. With $`g(n)\ge1` and $`t^2<0.063` the distance is at most $`g(n)+50t^4`.
Similarly $`|z-c|^2=1-2c\operatorname{Re}z+|z|^2\le1+128t^4+64t^6`, so
$`|z-c|\le1+67t^4\le g(n)+67t^4`, and the same holds for $`z'`. So from $`0` every word of four
blocks can be carried out at the radius $`g(n)+67t^4`. From another starting point $`w` the same
turns keep the distance $`|w|` to the first path, so the radius $`g(n)+67t^4+|w|` suffices.

*Two shifts.* Four blocks with signs $`c_1,c_2,c_3,c_4` map $`z` to
$`q^{16}z-\kappa(c_1q^{12}+c_2q^8+c_3q^4+c_4)`. Carry out the blocks $`+,+,-,+` and then undo the
blocks $`+,-,+,+`. The result is the shift by
$$`d=2\kappa q^{-12}(1-q^4).`
Carry out the blocks $`+,-,+,-` and then undo the blocks $`-,+,-,+`. The result is the shift by
$$`2\kappa q^{-16}(1-q^4+q^8-q^{12})=\tau d,\qquad\tau=q^4+q^{-4}=2\cos(8\pi/n).`
For $`n\ge25` we have $`1<\tau<2`. Since $`\tau` is an algebraic integer and not a whole number, it
is irrational. Moreover $`d\ne0` and $`|d|\le2\cdot2t^3\cdot4t=16t^4`.

*A walk that never repeats.* Take the radius $`g(n)+115t^4`. Start with $`\lambda=0`. If
$`\lambda<1`, add $`\tau`; if $`\lambda\ge1`, subtract $`1`. Then $`\lambda` stays between $`0` and
$`1+\tau`, so the points $`\lambda d` have absolute value at most $`48t^4`. Each step is one of the
two shifts or the inverse of the first, and the words for it start at the two points $`\lambda d`
before and after the step. By the paragraph before last they can be carried out. After $`N` steps
$`\lambda=i\tau-j` with $`i+j=N`, so no value repeats. Hence the orbit of $`0` is infinite at
$`g(n)+115t^4`, and also at the larger radius $`g(n)+272t^4`.
:::

Longer words give the sixth power. Here $`O(\theta^6)` means at most a fixed multiple of $`\theta^6`, for
all large $`n`.

:::theorem "large_order_sixth" (uses := "large_order_lower, infinite_of_orbit")
Let $`\theta=2\pi/n`. As $`n` grows,
$$`0\le r_c(n)-g(n)=O(\theta^6)\qquad\text{and}\qquad r_c(n)=1+\theta^2-(7/12)\,\theta^4+O(\theta^6).`
:::

_(Proved on paper.)_

:::proof "large_order_sixth"
Put $`q=\exp(-i\theta)`, $`g=g(n)`, $`x=2\theta` and $`h=1/\cos\theta-1`. Estimates are for
$`n\to\infty`. By {bpref "large_order_lower"}[] it suffices to find constants $`K` and $`n_0` such
that $`GG_n(g+Kx^6)` has an infinite orbit for $`n\ge n_0`. The expansion of $`r_c(n)` then follows
from $`g^2=5-4\cos\theta=1+2\theta^2-\theta^4/6+O(\theta^6)`.

The maps $`z\mapsto-z` and $`z\mapsto\bar z` commute and normalize $`GG_n(r)`. Adding them to the
group enlarges each orbit to at most four orbits of the same size. So we may use them freely. Write
$`\hat a(z)=-1+q(z+1)` and $`\hat b(z)=1+q(z-1)`.

*Short connections.* Let $`F(z)=h-e^{-ix}(z-h)`. Because $`h(1+q^2)=-(1-q)^2`, we have
$`F(z)=-\hat b(\hat a(z))`, and $`|1+F(z)|=|\hat b(\hat a(z))-1|=|\hat a(z)-1|`. So $`z\mapsto F(z)`
is available at radius $`r` whenever
$$`|1+z|\le r\quad\text{and}\quad|1+F(z)|\le r.`
For $`\sigma=\pm1` let $`Q_\sigma(z)=\sigma h+e^{-2ix}(z-\sigma h)`. Then $`Q_1=F^2`, and $`Q_{-1}`
is its conjugate by $`z\mapsto-z`. For real $`s` let
$$`L_s(w)=he^{ix}(2is\sin x+w),\qquad R_s(w)=he^{-ix}(2is\sin x+w).`
From $`1-e^{-2ix}=2ie^{-ix}\sin x` we get $`Q_\sigma(L_s(w))=R_{s+\sigma}(w)`. Hence first $`Q_1`
and then the inverse of $`Q_{-1}` takes $`L_s(w)` to $`L_{s+2}(w)`.

Fix $`D>0` and suppose that $`|s|\le7`, $`|w|\le Dx^3` and $`|\operatorname{Re}w|\le Dx^4`. The
points $`L_s(w)` and $`R_s(w)` are $`O(x^3)`, so their distance to $`-1` is $`1+O(x^3)`, which is
less than $`g=1+x^2/4+O(x^4)` for large $`n`. For the middle point of $`Q_1`,
$$`1+F(L_s(w))=\big(1+h(1+e^{-ix})\big)-h(2is\sin x+w).`
The first term equals $`q(2-q)`. It has modulus $`g` and imaginary part $`O(x^3)`. The second is
$`O(x^3)` with real part $`O(x^6)`. So the squared modulus is at most $`g^2+O(x^6)`. For $`Q_{-1}`
apply this after negation, since $`-L_s(w)=L_{-s}(-w)`. Thus the connections are available at radius
$`g+K_Dx^6` for some $`K_D`.

*Long returns.* Let $`M` be the largest odd integer with $`M\le\pi/x-2`, and let $`k=(\pi/x-M)/4`,
so that $`1/2\le k<1`. For $`j=k,k+2,k+4` put $`m=M-4(j-k)` and $`\alpha_j=(2j+1)x`. For large $`n`,
$`m` is a positive odd integer, and $`mx=\pi-4jx`. Then $`F^m(z)=h+e^{4ijx}(z-h)`, and substitution
gives
$$`F^m(L_j(w))=R_{-j}\big(e^{2i\alpha_j}w+ie^{i\alpha_j}C_j\big),\qquad C_j=4j\sin x\cos\alpha_j-2\sin(2jx)=O(x^3).`
We check that these moves are available. For $`0\le l\le m`,
$$`1+F^l(L_j(w))=1+h+he^{iu}V,\qquad V=e^{2ijx}\big(1-e^{ix}(2ij\sin x+w)\big),`
where $`u=-(l+2j)x` for odd $`l` and $`u=\pi-(l+2j)x` for even $`l`. In both cases
$`\alpha_j\le|u|\le\pi`. Write $`V=\alpha+i\beta` with real $`\alpha,\beta`. A Taylor expansion
gives $`V=1+(2j^2+2j)x^2+O(x^3)`, so that $`\alpha-x^2>0` and $`\beta=O(x^3)`. Using
$`\sqrt{x^4+\beta^2}\le x^2+\beta^2/(2x^2)`,
$$`\operatorname{Re}(e^{iu}V)\le(\alpha-x^2)\cos\alpha_j+|V-(\alpha-x^2)|\le\alpha\cos\alpha_j+O(x^4)`
$$`=\operatorname{Re}(e^{-i\alpha_j}V)+O(x^4)=\cos x-\operatorname{Re}w+O(x^4)=\cos x+O(x^4).`
Here we used $`1-\cos\alpha_j=O(x^2)` and $`\beta\sin\alpha_j=O(x^4)`. As $`h=O(x^2)` and
$`|V|=1+O(x^2)`,
$$`|1+F^l(L_j(w))|^2\le(1+h)^2+2(1+h)h\cos x+h^2+O(x^6)=g^2+O(x^6),`
uniformly in $`l`. After enlarging $`K_D` the three returns are available at radius $`g+K_Dx^6`.

The complex conjugate of $`R_{-j}(w')` is $`L_j(\bar w')`. So we can connect $`L_k(w)` to $`L_j(w)`,
make the long return, conjugate, and connect back. The result is $`L_k(J_j(w))` with
$$`J_j(w)=e^{-2i\alpha_j}\bar w-ie^{-i\alpha_j}C_j.`
Each $`J_j` is its own inverse. It preserves the form of the conditions on $`w`, with a larger $`D`.
So a composition of boundedly many $`J_j` is available at $`g+K_Dx^6` for suitable $`D`.

*An irrational rotation.* Let $`P_0` be $`J_k` followed by $`J_{k+2}`, and $`P_1` be $`J_{k+2}`
followed by $`J_{k+4}`. Both have linear part $`e^{-8ix}`. The constant term of $`J_j` followed by
$`J_{j+2}` is $`ie^{-i\alpha_{j+2}}(e^{-4ix}C_j-C_{j+2})`, and the inverse of $`P_1` followed by
$`P_0` is the shift by
$$`v=ie^{-i\alpha_{k+4}}\Delta,\qquad\Delta=C_k-2\cos(4x)\,C_{k+2}+C_{k+4}=-16\sin x\,\sin(4x)\,\sin((2k+5)x).`
So $`v\ne0`, $`|v|=O(x^3)` and $`|\operatorname{Re}v|=O(x^4)`. Conjugating by $`P_0` and by its
inverse gives the shifts by $`e^{-8ix}v` and $`e^{8ix}v`, and their product is the shift by
$`\tau v` with $`\tau=2\cos(8x)`. For large $`n` we have $`1<\tau<2`, and $`\tau` is an algebraic
integer, so it is irrational. The shifts by $`v` and $`-\tau v` are compositions of a fixed number
of the $`J_j`. For $`w=\lambda v` with $`0\le\lambda\le1+\tau` the conditions on $`w` hold with a
common $`D`, so one radius $`g+Kx^6` serves for all these moves.

Start at $`L_k(0)`. If $`\lambda\le\tau` add $`1` to $`\lambda`, and otherwise subtract $`\tau`.
Then $`\lambda` stays between $`0` and $`1+\tau`, and it never repeats because $`\tau` is
irrational. Since $`L_k` is injective, the enlarged orbit is infinite, and so is the original one.

The constant $`K` that this gives is large: about $`2.4\cdot10^5\,\theta^6` is added to $`g(n)` for
$`n=1600`. _(Numerical.)_
:::

_(Announced; no proof found.)_ On 10 July 2023 the forum member benpuzzles announced asymptotic upper and
lower bounds for all $`n\ge7`, and that the group of order 12 is infinite at the radius $`\sqrt2`
([page 14 of the thread](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
The plot with the bounds is no longer available.

# A second threshold

%%%
tag := "known-second"
number := false
-- Film: chapter 8, still "A second threshold" (notes/storyboards.md, Chapter 8): the radius line with
-- two marks for n = 5, 2.149 where some orbit becomes infinite and 2.656 where every orbit does.
-- It stands under the first paragraph. No existing figure shows this.
%%%

At the critical radius _some_ point has infinitely many places. _Every_ point of the two disks has
them from a second radius on. There every orbit is also _dense_ in the two disks: it comes arbitrarily
close to each of their points.

:::theorem "second_threshold" (lean := "TDCSG.Supercritical.superRadius_eq_of_admissible_equal, TDCSG.Supercritical.allInfinite_closedUnion_iff, TDCSG.Supercritical.density_iff_of_admissible_equal") (uses := "group_orbit, critical_radius_def")
Let $`T(5)=2\sqrt{4-\sqrt5}\approx2.656`, let
$`T(7)=\sqrt{\cos(\pi/7)^{-2}+16\sin^2(\pi/7)}\approx2.060`, and let $`T(n)=2` for $`n\ge8`. For
$`n=5` or $`n\ge7` and $`r>0` the following are equivalent:

* $`r\ge T(n)`;
* every point of the two disks has an infinite orbit;
* some orbit is dense in the two disks;
* every orbit of a point of the two disks is dense in them.
:::

So for fifths finite and infinite orbits live side by side from $`2.149` to $`2.656`.

Below radius $`2` the center $`-1` never moves. For $`n=5` and $`n=7` two
regular $`n`-gons that share two corners survive a little longer: the moves only permute their corners.

:::lemma_ "necklace" (uses := "group_orbit")
Let $`n\ge5` and $`N_n=\sqrt{\cos(\pi/n)^{-2}+16\sin^2(\pi/n)}`. If $`0<r<\max(2,N_n)`, some point
of the two disks has a finite orbit. If an orbit is dense in the two disks, every point of the two
disks has an infinite orbit.
:::

_(Proved on paper. What_ {bpref "second_threshold"}[] _needs from it is also proved in Lean.)_

:::proof "necklace"
For $`r<2` the center $`-1` lies outside the right disk, and it is fixed. Let $`2\le r<N_n` and
$`p=i\tan(\pi/n)`, so that $`|p+1|=|p-1|=1/\cos(\pi/n)\le1/\cos(\pi/5)<r`. The turns of $`p` about
$`-1` are the corners of a regular $`n`-gon, and $`p` and $`\bar p` are neighboring corners. The
next corner has squared distance
$$`\cos(\pi/n)^{-2}+4-4\cos(3\pi/n)/\cos(\pi/n)=\cos(\pi/n)^{-2}+16-16\cos^2(\pi/n)=N_n^2`
from $`1`, by $`\cos3y=4\cos^3y-3\cos y`, and the later ones are farther. So the right disk contains
only the corners $`p` and $`\bar p` of this polygon. By symmetry the two polygons together form a
set of $`2n-2` points that both moves map to itself.

For the last claim suppose that a point $`y` of the two disks has a finite orbit. If a point is
close enough to $`y`, every move that acts on it also acts on the corresponding place of $`y`, and
the difference of the two is only multiplied by a root of unity. So all points near $`y` have at
most $`N` places, for one number $`N` (`TDCSG.exists_pos_encard_orbit_le_of_finite`). A dense orbit
is infinite and enters this neighborhood, a contradiction.
:::

From $`T(n)` on, a few turns bring every point close to one with infinitely many places, and
with a little extra room it can copy that point's steps. For most orders $`n\ge8` some counter can always
be increased by a move, so the places cannot be finite in number.

:::proof "second_threshold" (uses := "necklace")
*This is a sketch.* The full proof is in Lean, in the three theorems that the statement names. The words
for orders 5 and 7, the tables for orders 8, 10 and 12, the counter for the other orders and the density
argument are also written out in the {repoFile "notes/supercritical-radii.md"}[note on supercritical radii] and the notes that it links.

*Below* $`T(n)`. We have $`N_5=2\sqrt{4-\sqrt5}>2` and $`N_7>2`, while $`N_n<2` for $`n\ge8`. So
$`\max(2,N_n)=T(n)`, and by {bpref "necklace"}[] each of the last three conditions fails for
$`r<T(n)`.

*All orbits are infinite from* $`T(n)` *on.* Larger disks keep every place, so one radius for each
$`n` is enough. Two facts are used.

(i) _Copying._ If $`0` has an infinite orbit at radius $`r`, every $`z` has one at radius $`r+|z|`. Make
the same moves, leaving out those that do not act on $`0`. The place of $`z` differs from the place of
$`0` by $`uz` with $`u^n=1`, so each place of $`z` belongs to at most $`n` places of $`0`.

(ii) _Descent._ If $`r\ge2`, turning toward the other center, about the two centers in turn, brings every
orbit to a point at distance at most $`2` from both.

*Orders 5 and 7* (`TDCSG.Supercritical.superRadius_five`, `TDCSG.Supercritical.superRadius_seven`). The
maps $`z\mapsto-z` and $`z\mapsto\bar z` carry orbits to orbits. Up to them, every orbit meets the triangle
with corners $`-1`, $`0`, $`i\tan(\pi/5)` for order 5, and $`0`, $`1`, $`i\tan(\pi/7)` for order 7. Cut the
triangle into four. At the radius $`T(n)` one word carries each part into the disk $`|z|\le1/2` for order
5, and $`|z|\le0.43` for order 7. For order 5 the words are

* at $`-1`: $`b^{-1}a^{-1}b^{-1}aba`;
* at $`0`: the empty word;
* at $`i\tan(\pi/5)`: $`bab\,a^{-1}b^{-1}a^{-1}b^{-1}`;
* in the middle: $`b^{-1}a^{-1}b^{-1}`.

The points that satisfy one disk condition form a convex set, so only the corners need checking. Now $`0`
has an infinite orbit at $`\sqrt{3+\varphi}` ({bpref "threshold_infinite"}[]) and
$`T(5)-\sqrt{3+\varphi}>1/2`; for order 7 it has one at $`1.623576155884372`
({bpref "seven_bounds"}[]), and this number plus $`0.43` is less than $`T(7)`. Apply (i).

*Orders* $`n\ge8` (`TDCSG.Supercritical.Height.overlap_le_of_eight_le`). Every orbit in question meets both
disks of radius $`1.98`, by (ii) and two more turns. It is enough that such an orbit is infinite at the
radius $`1.98`. For orders 8, 10 and 12 this follows as for orders 5 and 7, with points copied from the
chords of {ref "infinite-orbits"}[Chapter 6]. For the others suppose that such an orbit is finite. Write
its points in both disks as $`c(1-uy)` with a center $`c` and $`u^n=1`. A turn about $`c` changes only
$`u`, and seen from the other center the same point has $`-c` and $`2u^{-1}-y` in place of $`c` and $`y`.
Let $`F` be a map from $`\mathbb C` to $`\mathbb R` that turns sums into sums. Then
$$`F(2u^{-1}-y)=2F(u^{-1})-F(y),`
so $`|F|` increases when $`F(u^{-1})\ne0` and $`F(y)` does not have the same sign as $`F(u^{-1})`. For
$`n\ge13` a map $`F` built from a field automorphism of $`\mathbb Q(\exp(2\pi i/n))`, and for $`n=9` and
$`n=11` an explicit one, always allows finitely many steps after which $`|F|` has increased. This is
impossible on a finite set. The full argument is in the notes
{repoFile "notes/proofs/supercritical-height.md"}[on the counter] and
{repoFile "notes/proofs/supercritical-height-small.md"}[on orders 9 and 11].

*Density* (`TDCSG.Supercritical.density_iff_of_admissible_equal`). When an orbit is infinite, two of its
places reached with the same total angle can be as close together as we like. Their words then give, in
slightly larger disks, shifts by arbitrarily short vectors near the starting point. Let $`C` be the set of
all points that an orbit comes arbitrarily close to. For $`n\ge8` there is room for such shifts at radius
$`2`. If $`C` had an edge inside the two disks, they would make it a union of parallel straight pieces.
Such a line continues to a full chord of a disk, and a turn of the disk makes a second chord that crosses
the first, a contradiction. For $`n=5` and $`7` there is room only in the small disk about $`0`, so $`C`
contains that disk. Almost every point of the two disks has a path into it that touches no rim, and such a
path can be reversed for nearby points. So $`C` is everything.
:::

*A conjecture.* M. Gossow's
[2020 report](https://vrs.amsi.org.au/wp-content/uploads/sites/92/2020/01/gossow_martin_vrs-report.pdf)
asks which cuts arise when all words are used. This is his Conjecture 7.2, as we read it.

:::corollary "gossow_conjecture" (uses := "second_threshold, crystallographic")
Let $`\theta=\pi m/n` with $`n\ge1` and $`m` an integer without common factor with $`n`. Let $`S` be
the smallest set that contains $`-1` and $`1` and, for $`c=\pm1`, contains $`c+e^{i\theta}(s-c)`
whenever it contains $`s` and $`|s-c|\le4`. Then $`S` is infinite if and only if $`n>3`.
:::

_(Proved on paper, from a theorem that is proved in Lean.)_ Gossow has the case $`n\le3`; the infinite case
he left open. The proof of Theorem 1 in the 2023 paper comes close to it: it follows the point $`0` instead
of the two centers. Gossow's disks have radius $`2`, so a center is
turned when it lies within $`4` of the other center, as here; his Figure 11 leaves out the case of distance
exactly $`4`.

:::proof "gossow_conjecture"
Let $`N` be the order of $`e^{i\theta}`. If $`m` is even, then $`n` is odd and $`N=n`. If $`m` is
odd, $`N=2n`. So $`N\in\{1,2,3,4,6\}` if $`n\le3`, and $`N=5` or $`N\ge7` if $`n>3`.

The rule for $`c` turns the disk $`|s-c|\le4` by $`e^{i\theta}`, a permutation of finite order. Its
powers include the turn by $`e^{-2\pi i/N}` and all inverses. So for $`N\ge2` the set $`S` is the
union of the orbits of $`-1` and $`1` under $`GG_N(4)`. If $`n>3`, then $`4>T(N)`, and both orbits
are infinite by {bpref "second_threshold"}[]. If $`n\le3`, then $`S` is bounded and lies in
$`\mathbb Z[e^{i\theta}]`, which is $`\mathbb Z`, $`\mathbb Z[i]` or $`\mathbb Z[e^{2\pi i/3}]` and
has finitely many elements in any bounded set.
:::

# Two different turns

%%%
tag := "known-mixed"
number := false
%%%

Let the left disk turn by half a turn and the right one by $`1/n` of a turn.

The half-turn makes a left disk of the right one. Both together are the equal game at another
size.

:::theorem "half_turn" (lean := "TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.first_halfTurn, TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.halfTurn_groups, TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.halfTurn_lower") (uses := "group_orbit, critical_radius_def, matching_order_attainment")
Let $`n\ge2` and $`s,h>0`. If $`GG_n(s)` is finite, so is $`GG_{2,n}(h,2s)`. If $`GG_n(s)` is
infinite and $`4s^2\le h^2+4`, then $`GG_{2,n}(h,2s)` is infinite. In particular, for $`n=5` and
$`n\ge7`, the smallest radius $`r` at which $`GG_{2,n}(r,r)` is infinite is $`2r_c(n)`, and the same
holds for $`GG_{n,2}(r,r)`.
:::

:::proof "half_turn"
Use the coordinate $`z=(w+1)/2` for the points $`w` of $`GG_{2,n}(h,2s)`. The turn of order $`n`
becomes $`b`, the rotation of the disk $`|z-1|\le s` from $`GG_n(s)`. The half-turn becomes $`\tau`,
the map $`z\mapsto-z` for $`|z|\le h/2` and the identity elsewhere. Let $`\nu(z)=-z` on the whole
plane. Then $`a` is $`\nu`, then $`b`, then $`\nu`.

*Finite.* Every orbit of the group generated by $`\tau` and $`b` lies in an orbit of the group
generated by $`\nu` and $`GG_n(s)`, which consists of at most two orbits of $`GG_n(s)`. So if
$`GG_n(s)` is finite, the orbits of the first group have at most $`2|GG_n(s)|` points, and it is
finite by {bpref "two_disk_finite"}[].

*Infinite.* Let $`p` have an infinite orbit under $`GG_n(s)` ({bpref "matching_order_attainment"}[])
and let $`4s^2\le h^2+4`. Follow the orbit, but represent a point $`z` by $`z` while it is turned
about $`1`, and by $`-z` while it is turned about $`-1`. Turns about $`1` are made by $`b`. A turn
about $`-1` takes $`-z` to $`-a(z)=b(-z)`, so it is also made by $`b`. The representation changes
only when $`z` lies in both disks, and then
$$`|z|^2=(|z-1|^2+|z+1|^2)/2-1\le s^2-1\le h^2/4,`
so $`\tau` makes the change. The orbit of $`p` or of $`-p` under $`\tau` and $`b` thus contains $`z`
or $`-z` for each $`z` in an infinite set.

*The critical radius.* Take $`h=2s=r`. Then $`4s^2\le h^2+4` holds, so the group with both radii
$`r` is infinite exactly when $`GG_n(r/2)` is. By {bpref "matching_order_attainment"}[] this happens
exactly for $`r/2\ge r_c(n)`. Exchanging the two centers gives the other order of $`2` and $`n`.

For any two orders from 2 on, a smallest radius with an infinite group exists if there is any
(`TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.infinite_group_iff`).
:::

# Open problems

%%%
tag := "known-open"
number := false
%%%

_(Open, as far as we know.)_ See the {repoFile "notes/literature-critical-radii.md"}[literature note] and
its {repoFile "notes/literature-check.md"}[check].

1. What is $`r_c(7)`? At the critical radius some point on a rim has an infinite orbit. Do finitely many
   moments at which it lands exactly on a rim determine $`r_c(7)`?
2. Is $`r_c(n)` always an algebraic number, a root of a polynomial with whole-number coefficients? Is there
   one formula? The 2023 paper asks this.
3. Do all infinite two-disk groups have an element of infinite order? Open are, for example, orders 8 and
   12 at the critical radius, orders 5 and 7 together, and disks of different size.
4. Is $`r_c(n)>g(n)` for every $`n\ge7`, and how large is the gap? It is proved for $`n=7,8,10,12` and for
   $`n=4m` with $`m\ge3` odd ({repoFile "TDCSG/CriticalRadius/LensCycles.lean"}[Lean]), and order $`5` is settled.
5. For some order with $`d(n)\ge6`, can one name a number and prove that the group is finite below it and
   infinite at it? One counter cannot do it ({bpref "no_single_counter"}[]); can several?
6. Above $`r_c(n)` there are uncountably many infinite clusters. How are they distributed? Call all points
   that joins could reach without the window one _family_. Each family seems to have exactly one infinite cluster
   ({repoFile "notes/percolation.md"}[note]). _(Numerical.)_
7. The 2023 paper's table goes on beyond $`12`. For large $`n`, can one prove that some cluster is infinite
   close to its value? Computations suggest it ({repoFile "notes/percolation.md"}[note]). _(Numerical.)_
8. What is the critical radius for other pairs of orders, or for disks of different size?

{ref "verification"}[Chapter 9] shows how to check the Lean proofs.

# Side remarks

%%%
tag := "known-remarks"
number := false
%%%

*Earlier work.* From 2013 on the Twisty Puzzles forum discussed that infinite orbits stay infinite when
the radius grows, and asked for the smallest radius with infinitely many pieces; excerpts are in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf). On 22 June 2022 the
forum member will\_57 wrote that finiteness below the expected radius was unknown even for order 5
([page 13 of the thread](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).

*Names in Lean.* Infinite order is `orderOf g = 0`, and products act from right to left:
`permB 5 r ^ 2 * permA 5 r` is our $`ab^2`. Some Lean statements on this page use short names that their
files define for themselves: `B` is $`1.623576155884372`; `g(n)` is $`|2-\exp(-2\pi i/n)|`; and, in the
upper bound for large $`n`, `g(q)` is $`|2-q|` and `t(q)` is $`|1-q|` with $`q=\exp(-2\pi i/n)`. The name of
a theorem shows, when the pointer rests on it, the statement written out.
