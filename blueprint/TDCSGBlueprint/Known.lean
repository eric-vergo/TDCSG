/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigureTheorems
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
-- Film: chapter 8, central film "The map of critical radii" (notes/storyboards.md, Chapter 8).
-- It stands under the opening text, above the table. No existing figure shows this.
%%%

_Four orders are settled. What about the others, and what happens beyond the critical radius?_

The critical radius is known exactly for turns by a fifth, an eighth, a tenth and a twelfth. For the
other orders we know bounds, computed values, and a few surprises. The sections below can be read in
any order.

Not everything here is proved, so watch the marks.

* A numbered statement with a Lean panel is proved in Lean. In running text the Lean name is given.
* _(Proved on paper.)_ There is a written proof, here or behind a link. No computer has checked it.
* _(Numerical.)_ A computation suggests it. It is not a proof, and we say what it cannot show.
* _(Known.)_ It is older than this work, and the source is linked.
* _(Open.)_ Nobody has proved it, as far as we know.

Throughout, $`n` is the order of the turns, both disks have radius $`r` unless we say otherwise, and
$`r_c(n)` is the critical radius of order $`n`. Words are read from left to right.

# The map of critical radii

%%%
tag := "known-map"
number := false
%%%

For $`n=1,2,3,4,6` the group is finite at every radius ({bpref "crystallographic"}[]), so there is
nothing to find. For every other $`n` it is infinite from some radius on
(Lean: `TDCSG.CriticalRadius.infiniteRadii_nonempty_iff`; known from the 2023 paper linked below and
from Jinny Wu's [thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948)).
It is then already infinite at the critical radius itself
({bpref "matching_order_attainment"}[]). So there is one number to find for $`n=5` and for each
$`n\ge7`.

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

*The last column* is proved in Lean. The exact values are {bpref "critical_radius_five"}[] and
{bpref "other_exact"}[]. The four numbers themselves are older than this work: they go back to R. A.
Hearn and to the forum member benpuzzles, and they are in the 2023 paper
({ref "chord"}[Chapters 2] and {ref "infinite-orbits"}[6] have the details). New is the proof that
they are the critical radii. The bounds for order 7 and the lower bound
$`g(n)=\sqrt{5-4\cos(2\pi/n)}` have their own sections below.

*The numerical column* is the table of the paper
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950) by R. A. Hearn, W. Kretschmer,
T. Rokicki, B. Streeter and E. Vergo. _(Known. Numerical.)_ The method is to follow the images of
points for a very long time, at least $`10^{10}` images for each entry, and to see at which radius
the count seems to stop ending. The authors expect about five correct decimals, and say that the
values may be too low. The entries for 8 and 10 are in fact slightly below the exact values. Such a
table proves nothing in either direction: a long orbit may still end, and a point that was not tried
may already have an infinite one.

*A second computation*, made for this project, used a different search. From each of at least 100
starting points it grew the set of places, always taking next the place that needs the smallest
radius, for a million steps, and it went on to ten million steps from the five best. It gives about
$`1.40848` for $`n=9`, and it agrees with the table to within $`4\cdot10^{-6}` for the orders from
13 on that were compared. At orders 5, 8, 10 and 12, where the exact value is known, it comes out too
low, by between $`1.3\cdot10^{-5}` and $`2.5\cdot10^{-4}`. In general its results are neither upper
nor lower bounds: the search may stop too early, or miss the best region. The method and the data are
in the {repoFile "notes/percolation.md"}[percolation note]. _(Numerical.)_ Two methods that agree
are still not a proof.

*What the table suggests.* The critical radius does not simply fall as $`n` grows: 8 lies above 7,
and 10 and 12 lie above their neighbors. For large $`n` the values come down to $`1`, and they hug
the curve $`g(n)`. That last part is a theorem, and it has its own section.

# One word, repeated for ever

%%%
tag := "known-infinite-order"
number := false
-- Film: chapter 8, small film "Infinite order" (notes/storyboards.md, Chapter 8): the word ab^{-1}
-- at the radius sqrt(3+phi), replayed on the chord. It stands after the statement "power_words".
-- Until it exists the figure "exchanged-intervals" of Chapter 2 shows the same exchange.
%%%

An infinite group has infinitely many rearrangements. Does it contain a single one that already
gives infinitely many when it is repeated? Take a word and play it again and again. If after some
number of rounds every point of the plane is home, the rearrangement has _finite order_, and the
smallest such number of rounds is its order. If this never happens, it has _infinite order_.

This does not follow from the group being infinite. There are infinite groups, generated by finitely
many elements, in which every element has finite order; some of them even consist of exchanges of
boxes in three-dimensional space ([Y. Cornulier and O. Lacourte](https://arxiv.org/abs/2209.02300)).
The 2023 paper asks whether every infinite two-disk group has an element of infinite order.

For fifths the answer is yes.

*Reason.* On the chord of {ref "chord"}[Chapter 2] three words did the work, one for each piece. It
turns out that all three are the same short word, $`ab^{-1}`, repeated 7, 7 or 9 times. Repeating
one word is therefore enough to carry a point of the chord round the circle for ever.

:::theorem "infinite_order_five" (lean := "TDCSG.InfiniteOrder.Statements.orderOf_five, TDCSG.InfiniteOrder.Statements.infinite_five_iff, TDCSG.InfiniteOrder.Statements.exists_five_iff") (uses := "critical_radius_five, exchange_lemma")
At the critical radius $`\sqrt{3+\varphi}` the elements $`ab^{-1}` and $`ab^2` of $`GG_5` have
infinite order. For every real $`r`, the group $`GG_5(r)` is infinite if and only if it contains an
element of infinite order, and this happens exactly for $`r\ge\sqrt{3+\varphi}`.
:::

_(The case of_ $`ab^{-1}` _is known: the 2023 paper.)_ That paper says, just before its Theorem 2,
that at order 5 and this radius the single generator $`ab^{-1}` behaves in the same way, and that
the proof is omitted for space. So the statement is theirs. The proofs below and in Lean were made
for this project, as was the extension to all larger radii.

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

The next two statements give the argument for $`ab^{-1}` in full. The first says when repeating one
element cannot end.

*Reason.* Walk on a line. Left of $`0` step right by $`1`; right of $`0` step left by $`\lambda`.
You stay between $`-\lambda` and $`1`, and because $`\lambda` is irrational you never stand twice on
the same spot. Every step is some number of rounds of $`g`, so $`g` never brings the starting point
back for good. A few starting points may be exceptions. We allow a _countable_ set of them: a set
whose members can be written in one list, which may be infinite. The points of an interval are too
many for any list, so a good starting point always remains.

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

Now use the chord. As in {ref "chord"}[Chapter 2] let $`\zeta=\exp(2\pi i/5)` and
$`E=\zeta-\zeta^2`, so that $`|E|^2=3-\varphi` and the chord runs from $`-E` to $`E`. It is
convenient to measure from the end $`-E`: the point with parameter $`s` is $`(s-1)E`, for
$`0\le s\le2`. The two cuts are then at $`s=2-\varphi` and $`s=4-2\varphi`.

*Reason.* Spell the three words with $`a` and $`b^{-1}` only, using that five turns undo themselves.
Then compare with $`ab^{-1}ab^{-1}\ldots`. The long word contains some extra letters. Each extra
letter meets the point while it is outside that letter's disk, so it does nothing.

:::lemma_ "power_words" (uses := "word_action, exchange_lemma")
Let $`r=\sqrt{3+\varphi}` and $`g=ab^{-1}`. In the interiors of the three pieces of the chord, the
three words of {bpref "word_action"}[] act as $`g^7`, $`g^7` and $`g^9`. That is, $`g^7` adds
$`2\varphi-2` to $`s` when $`0<s<4-2\varphi` and $`s\ne2-\varphi`, and $`g^9` subtracts
$`4-2\varphi` from $`s` when $`4-2\varphi<s<2`. Hence $`ab^{-1}` has infinite order.
:::

_(Proved on paper.)_ The conclusion, that $`ab^{-1}` has infinite order, is also proved in Lean, as
part of {bpref "infinite_order_five"}[].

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

*Other orders.* A turn by a fifth is two turns by a tenth. So the group of order 10 contains the
group of order 5 with the same radius, and whatever has infinite order in the smaller group has it
in the larger.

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

The numbers $`1.91`, $`1.72` and $`1.7` are only as good as the words we found. Nothing special is
known to happen there. The critical radii are smaller: about $`1.711`, $`1.543` and $`1.377`. So at
the critical radius itself the question is settled for orders 5 and 10, and open for 8 and 12.

For other orders we can do it when the disks are large enough.

*Reason.* We need a word that shifts some points one way and other points the other way. Look at the
rim of a very large disk from close by. It is almost a straight line. Far inside both disks, a
suitable word shifts points by any small vector we like. Combine such shifts with a turn that a
point feels only when it is on the inner side of the rim. The rim then decides which way the point
is shifted, and this is again the exchange of two intervals.

:::theorem "infinite_order_large" (lean := "TDCSG.InfiniteOrder.Statements.exists_radius_iff, TDCSG.InfiniteOrder.Statements.exists_radius_of_gcd") (uses := "exchange_lemma, crystallographic, infinite_order_five")
Let $`n\ge1`. If $`n` is not $`1,2,3,4` or $`6`, there is a radius $`r_0` such that $`GG_n(r)`
contains an element of infinite order for every $`r\ge r_0`. If $`n` is one of these five numbers,
no radius has such an element. If the greatest common divisor of $`n_1,n_2\ge1` is not $`1,2,3,4` or
$`6`, the same holds for $`GG_{n_1,n_2}(r,r)` with $`r` large.
:::

The proof gives no useful value for $`r_0`.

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

*What is not known.* _(Open.)_ For an equal order $`n\ge7` there is a gap between $`r_c(n)` and the
radii above, where the group is infinite and we know no element of infinite order. A word that works
at one radius need not work at a larger one, since it then moves other points. In fact $`ab^2` at
order 5 seems to have finite order at some larger radii. _(Numerical.)_ With starting points
$`x_0+x_1\zeta+x_2\zeta^2+x_3\zeta^3`, $`|x_j|\le3`, every orbit that was tried closed up within
$`3\cdot10^7` steps at the radii tested between $`2.65` and $`4`; starting points outside this list
were not tried.

*A candidate for order 12.* _(Numerical.)_ At the critical radius of order 12 follow the point
$`-2\zeta+\zeta^3`, $`\zeta=\exp(\pi i/6)`, under $`ab^{-1}`. In exact integer arithmetic it does
not come home in $`10^9` steps. Look at its returns to the line through this point in the direction
$`\zeta`. They take $`91` steps, once $`112`, and otherwise one of the values $`361`, $`1265`,
$`4881`, $`19345,\ldots`. From $`361` on, each value is four times the one before, minus $`179`, and
it occurs about half as often. Such a pattern suggests that the orbit is infinite. It proves
nothing, because all the evidence is finite.

# Points that join up

%%%
tag := "known-percolation"
number := false
-- Film: chapter 8, small film "Percolation" (notes/storyboards.md, Chapter 8). It stands after the
-- example with six points: points of the window are joined when (z+w)^n = 1, and a cluster grows
-- with the radius. No existing figure shows this.
%%%

The whole question can be asked without any turning. Take the closed disk of radius $`r/2` about
$`0`. This is the window of {ref "centers"}[Chapter 3], seen from the point. Join two of its points
$`z` and $`w` when
$$`(z+w)^n=1,`
that is, when their sum is one of the $`n` corners of the regular $`n`-gon with center $`0` and one
corner at $`1`. Start at one point, go along the joins as far as you can, and collect all points you
reach. This collection is the _cluster_ of the starting point.

*The small example.* Take $`n=5`, $`r=2.13` and the point $`0.93`. It is joined to $`1-0.93=0.07`
and to nothing else, because the other four partners lie outside the disk of radius $`1.065`. The
point $`0.07` is joined to five points: $`0.93` and four more. Those four have no other partners. So
the cluster has six points. They are the six centers of {ref "centers"}[Chapter 3], seen from the
point: a left center $`c` gives $`x-c`, and a right center $`c` gives $`c-x`. In the same way the
point $`1/5` has a cluster of 131 points.

The clusters decide the question: a point has infinitely many places exactly when its cluster is
infinite.

*Reason.* A turn of the disk that holds a point does not change the point's distance to the center.
What changes is how the other disk sees it. Passing from the view of one disk to the view of the
other is one join.

:::theorem "percolation" (lean := "TDCSG.CriticalRadius.SwitchAdj, TDCSG.CriticalRadius.switchCluster, TDCSG.CriticalRadius.infinite_orbit_physical_iff, TDCSG.CriticalRadius.infinite_GG_iff_exists_infinite_switchCluster") (uses := "group_orbit, matching_order_attainment")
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

So the critical radius is a threshold of a familiar kind. In a small disk every cluster is finite.
As the disk grows, more points find partners, and at $`r=r_c(n)` the first infinite cluster appears.
In physics the sudden appearance of an infinite connected cluster is called _percolation_, and we
borrow the word. Usually the joins there are drawn at random. Here nothing is random.

One may even choose the starting points in advance. A set of points is _dense_ in the plane if it has
points in every disk, however small. An example is the set of all sums that can be made from the
corners of the regular $`n`-gon above, where each corner may be added or subtracted as often as we
like. This set is written $`\mathbb Z[\zeta]`, with $`\zeta=\exp(2\pi i/n)` for the corner next to
$`1`. It is dense for $`n=5` and $`n\ge7`.

*Reason.* Give an infinite walk a little more room, and a nearby starting point can copy all its
steps. A dense set has a starting point near enough.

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

*Sums, not differences.* It matters that the rule asks for the sum. Join $`z` and $`w` instead when
$`z-w` or $`w-z` is an $`n`th root of unity. For even $`n` nothing is lost, but for odd $`n` one
gets the threshold of order $`2n`. So for order 5 and $`\sqrt{4-\varphi}\le r<\sqrt{3+\varphi}` this
second rule has an infinite cluster although the group $`GG_5(r)` is finite.

:::theorem "difference_rule" (lean := "TDCSG.CriticalRadius.exists_infinite_normalizedWalk_iff_even, TDCSG.CriticalRadius.exists_infinite_normalizedWalk_iff_odd, TDCSG.CriticalRadius.finite_GG_five_and_exists_infinite_normalizedWalk") (uses := "percolation, critical_radius_five, other_exact")
Let $`n\ge1`, and join two points of the disk of radius $`r/2` when their difference, in one order
or the other, is an $`n`th root of unity. For even $`n` there is an infinite cluster if and only if
$`GG_n(r)` is infinite. For odd $`n` there is one if and only if $`GG_{2n}(r)` is infinite.
:::

:::proof "difference_rule"
Let $`n` be even, so that $`-1` is an $`n`th root of unity. Negate every second point of a walk in
which consecutive points have a difference that is a root of unity. Then consecutive points have a
sum that is a root of unity, and conversely. So the cluster of a point under either rule is
contained in $`C\cup(-C)`, where $`C` is its cluster under the other rule, and one is infinite if
and only if the other is. Apply {bpref "percolation"}[]. Let $`n` be odd. The $`n`th roots of unity
and their negatives together are the $`2n`th roots of unity, so the rule for $`n` is the rule for
the even order $`2n`.
:::

*How many infinite clusters?* _(Open.)_ Two joins in a row change a point by the difference of two
corners. So a cluster stays in a small family of points. Write $`(1-\zeta)\mathbb Z[\zeta]` for the
set of all sums of such differences. The family of $`x` consists of the points $`x+v` with $`v` in
this set, together with all points that are one join away from one of them. When $`n` is a power of a
prime number $`p`, the points $`x+v` with $`v\in\mathbb Z[\zeta]` are divided among $`p` families of
this kind, which for general $`x` are different: 5, 7, 2 and 3 of them for $`n=5,7,8,9`. For all
other $`n`, such as 10 and 12, there is only one. By {bpref "percolation_everywhere"}[] each family
has an infinite cluster once $`r>r_c(n)`, since $`(1-\zeta)\mathbb Z[\zeta]` is dense too.

Our computations suggest that each family has exactly one. _(Numerical.)_ For $`n=5,7,8,9,10,12` we
took up to 600 starting points within one family and kept those whose clusters reached a million
points. Whenever there were at least two of them, they all turned out to be connected. This test
cannot see an infinite cluster that visits only a small region which was not sampled, and it says
nothing about radii that were not tried.

# Turning by a seventh

%%%
tag := "known-seven"
number := false
-- TODO(credit): the computation of 3 October 2022 is credited to T. Rokicki by his real name. The repository
-- records no forum name for him and no link to the single post; Eric to confirm.
%%%

Seven is the first order after 5 with an infinite group, and it is harder. We can only pin the
critical radius down between two bounds.

*Reason for the lower bound.* If the group were infinite at radius $`1.621`, some point on a rim
would have infinitely many places. By symmetry a short arc of the rim is enough. A computer cuts the
arc into 61 pieces and, for each piece, lists all places that its points can reach. All the lists
end.

*Reason for the upper bound.* Look for a small copy of the whole game inside itself. At the radius
$`1.623576\ldots` there is a word that moves the points of a tiny disk exactly as the turn $`b`
moves the points of a full-size disk, only shrunk and turned. A finite orbit could not contain a
smaller copy of itself.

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
:::

The accounts of the two computations are the notes
{repoFile "notes/proofs/seven-frontier.md"}[on the lower bound] and
{repoFile "notes/proofs/critical-rotation-centres.md"}[on the upper bound].

*Where in the interval?* The numerical value $`1.623574` of the 2023 paper lies inside. On 3 October
2022 T. Rokicki, a coauthor of that paper, posted a careful computation for the single point $`0`
([page 13 of the thread](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).
_(Known. Numerical.)_ At radius $`1.62357411063` its orbit ends, with 37,238,893,877 points, and at
$`1.623575` it had not ended after $`2.5\cdot10^{11}` points. The first number suggests that $`0`
becomes infinite only later. It does not bound the critical radius from below, because another point
may have an infinite orbit earlier.

_(Open.)_ The exact value of $`r_c(7)` is not known. We do not even know whether it is an algebraic
number, that is, a root of a polynomial with whole-number coefficients.

# Why walls do not settle seven

%%%
tag := "known-barrier"
number := false
%%%

For fifths, the finite half worked like this. The walk of the centers has counters. Each counter has
walls, values that it cannot pass, and they come again and again. Below the critical radius the
walls hold, however close the radius is to it. Orders 8, 10 and 12 allow the same plan
({ref "walls-again"}[Chapter 7]). Why not order 7?

Count the numbers from $`1` to $`n` that share no factor with $`n`, and call the count $`d(n)`. For
$`n=5,8,10,12` it is $`4`. For $`n=7,9,14,18` it is $`6`, and for all other orders with infinite
groups it is larger still. This count says how many independent whole numbers are needed to name a
center. Two of the four are used up by the position in the plane when $`d(n)=4`, and what is left
over is under control. With six or more there is too much freedom.

To say this exactly, use an unfolded form of the graph in
{ref "known-percolation"}[Points that join up]. Its vertices are the pairs $`(c,v)` with $`c=\pm1`
and $`|v|\le R`, where $`R=r/2`. Join $`(-1,v)` to $`(1,v-\omega)` for every $`n`th root of unity
$`\omega` for which both are vertices. Reading $`(-1,v)` as $`v` and $`(1,v)` as $`-v` gives back
the clusters; each point is read from two vertices, so a component is infinite if and only if its
cluster is. Write $`\zeta=\exp(2\pi i/n)`, and let $`L=\mathbb Z[\zeta]` be the set of all sums of
corners of the $`n`-gon, each added or subtracted as often as we like. Along a walk $`v` changes by
corners, so it stays in one class $`x+L`, the set of all $`x+w` with $`w\in L`. A _counter_ is a
rule $`\ell` that gives every $`w\in L` a whole number, that turns sums into sums, so that
$`\ell(w+w')=\ell(w)+\ell(w')`, and that takes every whole number as a value. A vertex $`(c,v)`
with $`v\in x+L` has height $`\ell(v-x)`. A dead end is a vertex with at most one neighbor,
as in {ref "walls"}[Chapter 4], where dead ends were allowed to touch a wall. One _round_ deletes
all dead ends of the graph at once; new dead ends may then appear, and the next round deletes those.

:::theorem "no_single_counter" (uses := "percolation, matching_order_attainment")
Let $`d(n)\ge6`, let $`\ell` be a counter, and let $`m,M\ge0` be whole numbers. There is
$`R'<r_c(n)/2` such that the following holds for $`R'<R\le r_c(n)/2`, for every $`x`, for every real
function $`f` on the vertices with $`|f|\le M`, and for every real $`t`. Among the vertices with
$`v\in x+L`, some edge that survives $`m` rounds has $`\ell+f\le t` at one end and $`\ell+f>t` at
the other.
:::

_(Proved on paper.)_ The proof uses two theorems that are proved in Lean.

*In words.* For order 7, close to the critical radius, one counter has no walls at all: every value
is passed somewhere, even if we may adjust the counter by a bounded amount and ignore dead ends of
bounded depth.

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
{bpref "percolation"}[]. Suppose that all components for all $`R<R_c` have at most $`N` vertices.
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

This does not say that the group of order 7 is hard to understand by every method. It leaves open
proofs that stop a definite distance below $`r_c(n)`; such proofs exist, and the bound $`1.621` is
one. It leaves open adjustments that grow as the radius approaches the critical one, several
counters used together, and walls that depend on the component one looks at.

# Many small turns

%%%
tag := "known-large"
number := false
%%%

When $`n` is large, each turn moves points only a little. Then the critical radius comes close to
$`1`, the radius at which the disks first touch. We know how close, with a bound from each side.

*Reason.* The lower bound is $`g(n)=|2-\exp(-2\pi i/n)|`, the distance from $`a(0)` to the center
$`1`. For a smaller radius, no point of the lens can be moved forward by both $`a` and $`b` and stay
in the lens each time. So inside the lens there is no choice of route: the moves follow one another
like beads on a string, and a string without branches in a bounded region must end or close up.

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

_(Open.)_ We know no $`n` for which equality holds, and no proof that it never does.

In the other direction, not much more than $`g(n)` is enough.

*Reason.* Find two short words that shift the points near $`0` in the same direction, by two lengths
whose ratio is irrational. Then a point can wander on a short segment for ever and never repeat.

:::theorem "large_order_upper" (lean := "TDCSG.CriticalRadius.infinite_orbit_zero_norm_two_sub_exp_add, TDCSG.CriticalRadius.criticalRadius_le_norm_two_sub_exp_add") (uses := "critical_radius_def, infinite_of_orbit")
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

The theorem is proved in Lean with the constant $`272`. The smaller constant $`115` comes out of the
written proof. _(Proved on paper.)_

With a longer construction one gets the sixth power.

*Reason.* Four blocks change the distances by an amount of the size of $`t^4`. Use instead returns
to a neighborhood of $`0` that take a number of turns that grows with $`n`, and that come back with
much smaller changes of the distances. In the statement $`O(\theta^6)` stands for a quantity that is
at most a fixed multiple of $`\theta^6`, with the same multiple for all large $`n`.

:::theorem "large_order_sixth" (uses := "large_order_lower, infinite_of_orbit")
Let $`\theta=2\pi/n`. As $`n` grows,
$$`0\le r_c(n)-g(n)=O(\theta^6)\qquad\text{and}\qquad r_c(n)=1+\theta^2-(7/12)\,\theta^4+O(\theta^6).`
:::

_(Proved on paper.)_ The proof gives no explicit constant.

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
:::

*How good is this?* The hidden constant is large. The radius that suffices for the orbit constructed
in the proof exceeds $`g(n)` by about $`0.9\cdot10^5\,\theta^6` for $`n=120` and
$`2.4\cdot10^5\,\theta^6` for $`n=1600` (computed with 60 digits). _(Numerical.)_ The true gap
$`r_c(n)-g(n)` may be much smaller, or have another order.

*Who else.* _(Announced; no proof found.)_ On 10 July 2023 the forum member benpuzzles announced
asymptotic upper and lower bounds for all $`n\ge7`
([page 14 of the thread](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)).
The text of the post does not state the bounds. They were in an attached plot that is no longer
available, and we have found no written proof, so we cannot say how they compare with these. The
same post says that the group of order 12 is infinite at the radius $`\sqrt2`, with a proof that we
have not found either.

*Large clusters near the table values.* _(Numerical.)_ For $`n=27,29,31,33,35,40,41,53,80,81` we
tried between 100 and 500 random starting points for each order. For each order the search found one
whose cluster reaches the size at which the computation was stopped, between $`2\cdot10^7` and
$`10^8` points, at a radius at most $`5\cdot10^{-7}` above the value in the 2023 table; for
$`n=31` this was seen only at a radius $`10^{-6}` above it. Such a run suggests that $`r_c(n)` is not
above that radius. It does not prove it, because reaching the stop does not show that a cluster is
infinite: for $`n=33` one cluster ends with 41,690,612 points at $`1.03551247` and passes $`10^8`
points at $`1.0355125`. The search found nothing at a clearly smaller radius either, but that does
not exclude a smaller $`r_c(n)`. Only for $`n=33,80,81` is this excluded, because there the lower
bound $`g(n)` agrees with the table to within $`5\cdot10^{-7}`.

# A second threshold

%%%
tag := "known-second"
number := false
-- Film: chapter 8, still "A second threshold" (notes/storyboards.md, Chapter 8): the radius line with
-- two marks for n = 5, 2.149 where some orbit becomes infinite and 2.656 where every orbit does.
-- It stands under the first paragraph. No existing figure shows this.
%%%

At the critical radius _some_ point has infinitely many places. Many other points may still have
only a few. For instance the center $`-1` stays where it is as long as the right disk does not reach
it, that is for $`r<2`. When does _every_ point of the two disks have infinitely many places? There
is a second radius at which this happens. At the same radius the places begin to fill the two disks:
every orbit then comes arbitrarily close to every point. We say that the orbit is _dense_.

:::theorem "second_threshold" (lean := "TDCSG.Supercritical.superRadius_eq_of_admissible_equal, TDCSG.Supercritical.allInfinite_closedUnion_iff, TDCSG.Supercritical.density_iff_of_admissible_equal") (uses := "group_orbit, critical_radius_def")
Let $`T(5)=2\sqrt{4-\sqrt5}\approx2.656`, let
$`T(7)=\sqrt{\cos(\pi/7)^{-2}+16\sin^2(\pi/7)}\approx2.060`, and let $`T(n)=2` for $`n\ge8`. For
$`n=5` or $`n\ge7` and $`r>0` the following are equivalent:

* $`r\ge T(n)`;
* every point of the two disks has an infinite orbit;
* some orbit is dense in the two disks;
* every orbit of a point of the two disks is dense in them.
:::

So for fifths there are three ranges. Below $`2.149` every orbit is finite. From $`2.149` to
$`2.656` finite and infinite orbits live side by side. From $`2.656` on every orbit is infinite, and
dense.

All of this is proved in Lean. The proof folded below shows on paper which radii give only infinite
orbits; for orders 8, 10 and 12 it names one step without carrying it out. For density it gives only
an outline.

*Reason for the lower half.* Below radius $`2` the center $`-1` never moves. For $`n=5` and $`n=7`
something survives a little longer: a ring of points, two regular $`n`-gons that share two corners,
which the moves only permute among themselves.

*Reason for the upper half.* A few turns bring every point of the two disks close to a point that is
already known to have infinitely many places. A nearby point can copy its steps, because the disks are
a little larger than that point needs. For most orders $`n\ge8` there is another way: some counter
can always be increased by a move, so the places cannot be finite in number.

:::lemma_ "necklace" (uses := "group_orbit")
Let $`n\ge5` and $`N_n=\sqrt{\cos(\pi/n)^{-2}+16\sin^2(\pi/n)}`. If $`0<r<\max(2,N_n)`, some point
of the two disks has a finite orbit. If an orbit is dense in the two disks, every point of the two
disks has an infinite orbit.
:::

_(Proved on paper.)_ What the next statement needs from it is also proved in Lean, as part of that
statement.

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

:::proof "second_threshold" (uses := "necklace")
*Below* $`T(n)`. We have $`N_5=2\sqrt{4-\sqrt5}>2` and $`N_7>2`, while $`N_n<2` for $`n\ge8`. So
$`\max(2,N_n)=T(n)`, and by {bpref "necklace"}[] each of the last three conditions fails for
$`r<T(n)`.

*All orbits are infinite from* $`T(n)` *on.* Larger disks keep every place, so it is enough to
treat one radius for each $`n`. Three facts are used.

(i) _Copying._ If $`0` has an infinite orbit at radius $`r`, every $`z` has one at radius $`r+|z|`.
Make the same moves, leaving out those that do not act on $`0`. The place of $`z` differs from the
place of $`0` by $`uz` with $`u^n=1`, so each place of $`z` belongs to at most $`n` places of $`0`.

(ii) _Descent._ Let $`r\ge2`. If $`z` has distance $`d` from a center $`c` with $`0<d\le r`, some
power of the turn about $`c` brings it to a point whose squared distance from $`-c` is at most
$`d^2+4-4d\cos(\pi/n)`. For $`d>2` this is less than $`d^2-2`, so finitely many such steps, about the
two centers in turn, bring every orbit into the two disks of radius $`2`. For $`d\le2` it is at most
$`4`, so one more step brings the orbit to a point at distance at most $`2` from both centers.

(iii) _Symmetry._ The maps $`z\mapsto-z` and $`z\mapsto\bar z` carry orbits to orbits. So we may use
them freely when we bring a point close to $`0`.

*Order 5.* By (ii) and (iii) we may start in the disk of radius $`2` about $`-1`. At radius $`2` all
orbits are finite, because $`2<\sqrt{3+\varphi}` ({bpref "critical_radius_five"}[]). Among all points that can be reached from the start
at this radius, symmetries included, take one that is nearest to $`-1`. Turn it about $`-1` until its
direction from $`-1` is within $`\pi/5` of the direction to $`1`. Its real part is not positive,
since otherwise its negative would be nearer to $`-1`. After a reflection it lies in the triangle with
corners $`A=-1`, $`B=0` and $`C=i\tan(\pi/5)`. The midpoints of the sides cut this triangle into
four. At the radius $`T(5)` one word carries each part into the disk $`|z|\le1/2`:

* the part at $`A`: $`b^{-1}a^{-1}b^{-1}aba`;
* the part at $`B`: the empty word;
* the part at $`C`: $`bab\,a^{-1}b^{-1}a^{-1}b^{-1}`;
* the middle part: $`b^{-1}a^{-1}b^{-1}`.

Only the corners of the four parts need checking. That each letter meets the point inside its disk, and
that the last point lies in $`|z|\le1/2`, are conditions of the form “a rotated and shifted copy of
the point lies in a given disk”. The points that satisfy such a condition form a convex set, so a
triangle satisfies it when its corners do. On its way the corner $`C` lies exactly on a rim once;
this is where the full radius $`T(5)` is needed. Now $`0` has an infinite orbit at
$`\sqrt{3+\varphi}` ({bpref "threshold_infinite"}[]), and $`T(5)-\sqrt{3+\varphi}>1/2`. By (i)
every point of $`|z|\le1/2` has an infinite orbit at $`T(5)`, and so has every point of the two
disks.

*Order 7.* Put $`\tau=\tan(\pi/7)`, $`c=\cos(2\pi/7)>1/2` and $`s=\sin(2\pi/7)`, and work at the
radius $`T(7)`. By (iii) the orbit, symmetries included, has points in the left disk. Among these take
one whose squared distance from $`-1` is less than $`1` above the greatest lower bound. Turn it about
$`-1` and reflect it, so that it becomes $`x+iy` with $`0\le y\le(1+x)\tau`. Then $`x\le1/4`, since
passing to the negative lowers the squared distance by $`4x`. If $`x\le0`, or if $`y\le(1-x)\tau`,
the point or its mirror image in the imaginary axis lies in the triangle with corners $`0`, $`1`,
$`i\tau`. Otherwise turn it once counterclockwise about $`1` and reflect it in the real axis. This
gives $`x'+iy'` with $`x'=1+c(x-1)-sy` and $`y'=s(1-x)-cy`. From $`s=\tau(1+c)` and $`s\tau=1-c`
one finds
$$`x'\ge(2c-1)x\ge0,\qquad y'\ge\tau(1-3x)\ge0,\qquad y'-(1-x')\tau=(1-x)\tau-y<0,`
so this point lies in the triangle. Write $`P=3/4`, $`M=(1+i\tau)/2` and $`L=(1+3i\tau)/4`. Four words
carry the four parts of the triangle into $`|z|\le0.43`, and again only corners need checking:

* corners $`0,P,M`: $`bab\,a^{-1}b^{-1}a^{-1}`;
* corners $`1,M,P`: $`bab^2a`;
* corners $`M,L,0`: $`bab`;
* corners $`L,0,i\tau`: $`a^{-1}b^{-1}a^{-2}b^{-1}a^{-1}`.

Here $`i\tau` lies exactly on a rim once. The orbit of $`0` is infinite at $`1.623576155884372`
({bpref "seven_bounds"}[]), and this number plus $`0.43` is less than $`T(7)`. Apply (i).

*Into a smaller lens, for* $`n\ge8`. Let $`r=2`. Let $`d` be the distance of a point from a
center $`c`. A turn about $`c` that leaves the point at an angle $`t` from the direction of $`-c`
puts it at the squared distance
$$`4+d^2-4d\cos t=(d-2\cos t)^2+4\sin^2t`
from $`-c`. If $`0.05\le d\le2` and $`2^\circ\le|t|\le58^\circ`, this lies between $`0.05^2` and
$`1.98^2`. As $`n\ge8`, some power of the turn has such an angle $`t`: the smallest possible angle is
at most $`22.5^\circ`, and if it is less than $`2^\circ`, a neighboring one will do. By (ii) every
orbit has a point at distance at most $`2` from both centers, and one of the two distances is at
least $`0.05`. Two turns of this kind, about the one center and then about the other, bring it to a
point at distance at most $`1.98` from both centers. So it is enough to show that _every orbit that
meets both disks of radius_ $`1.98` _is infinite at the radius_ $`1.98`.

*Orders 8, 10 and 12.* Here even smaller radii suffice, namely $`\sqrt{12-6\sqrt2}\approx1.875`,
$`\sqrt{34-14\sqrt5}\approx1.642` and $`\sqrt{44-24\sqrt3}\approx1.559`. The plan is that of orders
5 and 7. The points that are copied lie on the chords of {ref "infinite-orbits"}[Chapter 6], or are
mirror images of such points, and the lens is cut into three strips, 13 triangles and 10 triangles.
These tables are only in Lean and in the notes linked at the end.

*A counter that always grows, for* $`n=9,11` *and* $`n\ge13`. Suppose that some orbit $`O` at
radius $`1.98` is finite and has a point in both disks. Let $`Y` be the set of all $`y` with
$`0.05\le|y|\le1.98` for which $`1-y` or $`-(1-y)` lies in $`O`. It is finite. It is not empty,
because the two distances of a point from the centers add up to at least $`2`. Let $`u^n=1`. If
$`y\in Y` belongs to the point $`c(1-y)`, turn this point about $`c` by the factor $`u^{-1}`, and
then about $`-c` by the factor $`u`. If $`|2u-y|\le1.98`, both turns act, and the result is
$`-c(1-(2u-y))`. So $`2u-y` lies in $`Y` as soon as its absolute value is between $`0.05` and
$`1.98`. Let $`F` be a map from $`\mathbb C` to $`\mathbb R` that turns sums into sums. Then
$$`F(2u-y)=2F(u)-F(y).`
So $`|F|` does not decrease if $`F(u)` and $`F(y)` do not have the same sign, and it increases if in
addition $`F(u)\ne0`. We choose $`F` such that for every $`y\in Y` a finite number of such steps
increases $`|F|`. This is impossible, since $`|F|` has a largest value on the finite set $`Y`.

*The case* $`n\ge13`. Let $`\omega=\exp(-2\pi i/n)`. For $`k` without common factor with $`n` the
map $`\omega\mapsto\omega^k` extends to a field automorphism of $`\mathbb Q(\omega)`, and then to a
$`\mathbb Q`-linear map on $`\mathbb C`. Let $`F` be its real part, so that
$`F(\omega^j)=\operatorname{Re}(w^j)` with $`w=\omega^k`. Take $`k=(n-1)/2` for odd $`n`,
$`k=n/2-1` if $`4` divides $`n`, $`k=n/2-2` for the other even $`n\ne14`, and $`k=3` for $`n=14`. If
$`n\ne14`, then $`3n/8<k<n/2`, so $`\operatorname{Re}w<0<\operatorname{Re}w^2`. By the formula above
it is enough to find, for each $`y`, directions $`u` at angles between $`2^\circ` and $`58^\circ`
from $`y` among which $`F(u)` takes both signs. For $`z\ne0` we use
$$`\operatorname{Re}(zw)+\operatorname{Re}(zw^{-1})=2\operatorname{Re}(w)\operatorname{Re}(z),`
the same formula for $`w^2`, and that $`\operatorname{Re}(z)` and $`\operatorname{Re}(zw)` are not
both $`0`, as $`w` is not real. Applied to $`z` and $`-z`, they give:

* If $`\operatorname{Re}w<0`, both signs occur among any three consecutive powers.
* If $`\operatorname{Re}w` and $`\operatorname{Re}w^2` have opposite signs, both signs occur among the
  powers with indices $`j-2,j-1,j+1,j+2`.
* If $`0<\operatorname{Re}w<1/2`, as for $`n=14`, both signs occur among any four consecutive
  powers. If the real parts $`x_0,\ldots,x_3` were all at most $`0`, then
  $`x_0+x_3=(2\operatorname{Re}w-1)(x_1+x_2)>0`.

For $`n\ge20` take the power of $`\omega` nearest to the direction $`30^\circ` away from $`y`, and
its two neighbors; the angles are between $`3^\circ` and $`57^\circ`. For $`13\le n\le19` let
$`\omega^j` be nearest to $`y`. If its angle is less than $`2^\circ`, use the indices $`j\pm1` and
$`j\pm2`. Otherwise use $`j-1,j,j+1`, and for $`n=14` also the next index on the side of $`y`. For
$`n=14` we have $`\operatorname{Re}w^2<0<\operatorname{Re}w`, so one of the last two rules always
applies.

*The cases* $`n=9` *and* $`n=11`. Let $`F` be $`\mathbb Q`-linear with the values
$$`(0,1,-1,1,-2,2,-1,1,-1)\quad\text{or}\quad(0,1,-1,-1,1,1,-1,-1,1,1,-1)`
at $`1,\omega,\omega^2,\ldots`. This is possible, since the values respect the relations
$`\omega^j(1+\omega^3+\omega^6)=0` for $`n=9` and $`1+\omega+\cdots+\omega^{10}=0` for $`n=11`, from
which all others follow. Let $`\omega^j` be nearest to $`y`.

* If $`|y|\le1.93`, use $`j-1,j,j+1`. The angles are at most $`60^\circ`, so
  $`2-|y|\le|2u-y|\le\sqrt{3.9025}<1.98`. Among three consecutive values both signs occur, so
  $`|F|` can be increased.
* If $`|y|>1.93`, it is enough to reach a point with $`|y|\le1.93` without decreasing $`|F|`. A
  step at an angle between $`2^\circ` and $`50^\circ` does reach one. For $`n=11` the indices
  $`j\pm1` have such angles, and their values do not have the same sign. For $`n=9`, if the angle of
  $`\omega^j` is at least $`2^\circ`, the same is true of the two powers on either side of $`y`.
* The rest is $`n=9`, $`|y|>1.93` and an angle less than $`2^\circ`, so $`|y-2\omega^j|<0.15`. For
  $`h=\pm1` make the step $`j+h`, and then either stop or make the step $`j+kh` with $`k=3` or $`4`.
  From $`2\omega^j` itself these lead to points of absolute value about $`1.37`, $`0.69` and
  $`1.53`, so from $`y` they stay between $`0.05` and $`1.93`. The effect on $`|F|` is that of one step
  with the value $`F(\omega^{j+h})` or $`F(\omega^{j+h})-F(\omega^{j+kh})` in place of $`F(u)`. For
  each $`j` these six numbers include one that is at least $`0` and one that is at most $`0`.

*Density (outline).* When an orbit is infinite, two of its places reached with the same total angle
can be as close together as we like. Their words then give, in slightly larger disks, shifts by
arbitrarily short vectors near the starting point.

For $`n=5` and $`7` let $`K` be the disk $`|z|\le1/2` or $`|z|\le0.43`. At the radius
$`T=T(n)` there is room to spare in $`K`, and there are short shifts in two independent directions. So
the orbit of every point of $`K` comes close to every point of $`K`. Let $`O` be the orbit of a point
of the two disks and $`C` the set of all points that $`O` comes arbitrarily close to. As $`O` has a
point in $`K`, the set $`C` contains $`K`. Suppose that $`C` misses some point inside the two disks of
radius $`2`. Then it misses a small disk about that point. A path from this small disk into $`K` might
touch a rim, and at a rim nearby points are treated differently, so it could not be reversed for
points that are only near $`O`. But touching a rim after some word means lying on one of countably many
circles of radius $`T` with algebraic centers. These circles do not cover the small disk. Take a point
$`q` in it outside all of them. Its path into $`K` touches no rim, so it is also a path at some radius
smaller than $`T`, and there nearby points follow the same steps. Reversing the path from its end in
$`K`, which lies in $`C`, shows that $`q` lies in $`C`, a contradiction. So $`C` contains the two
disks of radius $`2`, and by (ii) it contains the two disks of radius $`T`. The same descent carries
density to all larger radii.

For $`n\ge8` let $`r=2`. All orbits that meet the lens are infinite already at $`1.98`, so there are
short shifts at radius $`2`. If the set $`C` of an orbit had an edge inside the two disks, these shifts
would make the edge near each of its points a piece of a straight line, with all pieces near one
another parallel. Such a line continues to a full chord of a disk, and a turn of the disk makes a
second chord that crosses the first, a contradiction.

The remaining details are in the {repoFile "notes/supercritical-radii.md"}[note on supercritical
radii] and the notes that it links.
:::

*A conjecture that follows.* M. Gossow studied composites of two disk rotations, and at the end of
his
[2020 report](https://vrs.amsi.org.au/wp-content/uploads/sites/92/2020/01/gossow_martin_vrs-report.pdf)
asked which cuts arise when all words are used. His Conjecture 7.2 follows from the second
threshold, in the reading that we state here.

:::corollary "gossow_conjecture" (uses := "second_threshold, crystallographic")
Let $`\theta=\pi m/n` with $`n\ge1` and $`m` an integer without common factor with $`n`. Let $`S` be
the smallest set that contains $`-1` and $`1` and, for $`c=\pm1`, contains $`c+e^{i\theta}(s-c)`
whenever it contains $`s` and $`|s-c|\le4`. Then $`S` is infinite if and only if $`n>3`.
:::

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

_(Proved on paper, from a theorem that is proved in Lean.)_ Gossow writes the rule with the disks of
radius $`2`. We read it with the radius $`4`, as his algorithm and his figures do. He says that the
case $`n\le3` is proved; the infinite case is what his conjecture adds. The infinite case is close
to the proof of Theorem 1 in the 2023 paper, which follows the point $`0` instead of the two centers
and does not mention the conjecture.

# Two different turns

%%%
tag := "known-mixed"
number := false
%%%

Let the left disk turn by half a turn and the right one by $`1/n` of a turn. This case reduces
completely to two equal turns.

*Reason.* The half-turn about the left center can play the part of a mirror. It turns the right disk
into a left disk. One disk and its image under the half-turn are the two disks of the equal game, at
half the size. So the critical radius doubles.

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
:::

For example, a half-turn and a fifth have the critical radius $`2\sqrt{3+\varphi}\approx4.298`. Take
any two orders from 2 on and equal radii. If the group is infinite at some radius, there is a smallest
such radius (`TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.infinite_group_iff`). For other pairs of
different orders, and for disks of different size, we know no exact critical radius that does not
come from a case of equal orders. _(Open.)_

# Open problems

%%%
tag := "known-open"
number := false
%%%

These questions are open as far as we know. Our searches of the literature are described in the
{repoFile "notes/literature-critical-radii.md"}[literature note] and its
{repoFile "notes/literature-check.md"}[independent check].

1. What is $`r_c(7)`? Some point on a rim has an infinite orbit at the critical radius. Do finitely
   many contacts with the rims determine the value?
2. Is $`r_c(n)` an algebraic number for every $`n`, and is there one formula? The 2023 paper asks
   this. It is algebraic for $`n=5,8,10,12`.
3. Does every infinite two-disk group contain an element of infinite order? The 2023 paper asks this
   too. It does for order 5 and equal radii. For equal orders $`n\ge7`, radii near the critical one
   are open, in particular the critical radii of orders 8 and 12. Two different orders whose greatest
   common divisor is 1, 2, 3, 4 or 6, such as 5 and 7, are open at every radius with an infinite
   group; for other pairs the smaller radii are open. So are disks of different size.
4. Is $`r_c(n)>g(n)` for every $`n`, and how large is $`r_c(n)-g(n)` really?
5. Is there a proof that $`GG_7(r)` is finite all the way up to the critical radius, or $`GG_9(r)`,
   or the group of any other order with $`d(n)\ge6`? One counter is not enough.
6. Above the critical radius, does each family of {ref "known-percolation"}[Points that join up] have
   exactly one infinite cluster? For $`n=5,7,8,9` the points $`x+v` with $`v\in\mathbb Z[\zeta]`
   form several such families.
7. For large $`n`, say $`n\ge31`, can one prove that some cluster is infinite at a radius close to
   the value in the table?

So the four exact values stand like posts in a landscape that is otherwise known from bounds and
from computations. {ref "verification"}[Chapter 9] shows how the proofs in Lean are checked, and how
you can check them yourself.

# Side remarks

%%%
tag := "known-remarks"
number := false
%%%

*Earlier words for these ideas.* That an infinite orbit stays infinite when the radius grows, and
the question for the smallest radius with infinitely many pieces, are older than the 2023 paper.
They were discussed on the Twisty Puzzles forum from 2013 on, and D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf) has long
excerpts. On 22 June 2022 the forum member will\_57 wrote that finiteness below the expected radius
was not known even for order 5
([page 13 of the thread](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).

*Percolation in the literature.* Infinite clusters with a threshold are usually studied for random
models. In two brief searches we found no earlier description of orbits of disk rotations as
clusters whose threshold is the size of the disk.

*Infinite order in Lean.* Lean defines the order of an element as a natural number and uses $`0` for
infinite order. So `orderOf g = 0` in the panels says that $`g` has infinite order. The Lean words
are products of functions, applied from right to left: `permB 5 r ^ 2 * permA 5 r` is our $`ab^2`.

*Left out.* The library contains further results that this survey leaves out, on longest walks, on
the number of places, and on tensors built from words. The {repoFile "README.md"}[README] and the
folder {repoFile "notes"}[notes] list them.