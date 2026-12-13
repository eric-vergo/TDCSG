# Run budgets for fivefold wall centres

Authors: Eric Vergo, OpenAI GPT-6.2 Sol

Let $P(a)=\sum_i a_i\zeta^i$ be the physical projection of an integer label,
and let $\lVert a\rVert_1=\sum_i |a_i|$. A complete pair of forward runs is a
word block $a^ub^v$ with $u,v\ge1$. From the empty prefix, consecutive pairs
are successive maximal runs of the literal word. The endpoint is the centre of
the next left test, whose letter is appended after the counted runs. A word
with $m$ complete pairs followed by that letter has $2m$ switches.

For any preceding prefix with pulled left centre $p$, the intermediate right
test has centre $p+2\zeta^i$ and the next left test has centre
$p+2(\zeta^i-\zeta^j)$. The inverse affine word has linear part a power of
$\zeta$, so each run's pulled displacement is twice a fifth root of unity,
with sign determined by the order of the centres. Every choice of $i,j$ can
be programmed using $1\le u,v\le5$, even with the preceding prefix fixed.

Consequently the left centres after at most $m$ pairs from the empty prefix are
exactly $-1+2P(a)$ with $\sum_i a_i=0$ and $\lVert a\rVert_1\le2m$. Each pair
adds a difference of unit labels, which costs at most two in the sum of
absolute coordinates. Conversely a nonzero sum-zero label has a strictly
positive and a strictly negative coordinate. Subtracting the unit difference
at those coordinates preserves weight zero and removes exactly two from
$\lVert a\rVert_1$. Repeat to reach zero, then program the unit differences in
reverse order. The projection is injective on the weight-zero layer, so the
least number of pairs reaching the centre of a given label is exactly
$\lVert a\rVert_1/2$. The lower bound also applies to arbitrarily long runs.

For $F_{k+2}\le m<F_{k+3}$, the closest reachable left centres distinct from
$-1$ have displacement of length $2\lVert 1-\zeta\rVert(\varphi-1)^k$. Their
labels are the signed golden roots of scale $k$, each of which first appears
after $F_{k+2}$ pairs.

At scale $k$, an observation coordinate $z$ corresponds to the terminal left
test at $-1+2(\varphi-1)^k z$. The pattern stabilization theorems apply to these
terminal tests on each closed bounded observation window, with budgets
$F_{k+2}$, $\lfloor 3F_{k+2}/2\rfloor$, or more generally
$\lfloor p F_{k+2}/q\rfloor$ for nonnegative integers $p$ and positive integers
$q$.

## Exposing the terminal test

For a normal $\nu\in\mathbb C$, let $f(z)=\operatorname{Re}(z\overline\nu)$.
Take $a_i$ copies of $\zeta^i$ for positive coordinates and $-a_j$ copies of
$-\zeta^j$ for negative coordinates. The two lists have equal length, and
their combined sum is $P(a)$. Sort each list by increasing $f$ and then
interleave them, starting with a positive-coordinate direction. Let
$S=f(P(a))$. Suppose $S>0$, some positive-coordinate direction has score
strictly below $S$, and some signed negative-coordinate direction has
positive score.

The even prefixes are prefixes of an ascending list of pair sums. A positive
proper prefix of an ascending list has a positive term, so its remaining
terms are all positive and the full sum is strictly larger. Thus every even
proper prefix has sum below $S$. The odd prefixes start with the first left
displacement and add the ascending sums of the shifted pairs. A prefix of
the shifted pairs has sum at most the larger of zero and their total. So
each odd prefix is bounded by the larger of the first and the last odd
prefix. Sorting puts a score strictly below $S$ first and a positive score
last. The first and last odd prefixes therefore both have sum strictly below
$S$.

Program the chosen pairs in that order. The word uses exactly
$\lVert a\rVert_1/2$ pairs, and its earlier test centres $d$ satisfy
$f(d)<f(c)$, where $c=-1+2P(a)$ is the terminal test centre. For $r>0$, the
point $x=c+r\nu/\lVert\nu\rVert$ is on the terminal circle. In the direction
$\nu$, its displacement from every earlier centre has component strictly
larger than $r$, so the entire preceding prefix is active at $x$. Appending
the terminal test letter produces a discontinuity there.

The run-budget results are in `TDCSG.Walls.Path`, `TDCSG.Walls.PathMinimum`,
and `TDCSG.Walls.PathPattern`. The supporting-line construction is in
`TDCSG.Walls.PathSort`, `TDCSG.Walls.PathExposeRuns`, and
`TDCSG.Walls.PathExpose`. The geometric step from a supporting line to a
discontinuity is `TDCSG.Exterior.jump_of_exposing_normal` in
`TDCSG.Walls.NormalActive`, formalized by Eric Vergo and OpenAI GPT-6.2 Sol.
