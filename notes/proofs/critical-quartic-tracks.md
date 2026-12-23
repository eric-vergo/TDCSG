# The first radius as an infimum over two return words

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result.** Set $N=\operatorname{lcm}(m,n)$ and
$K=\mathbb Q(\exp(-2\pi i/N))$. For admissible orders with
$[K:\mathbb Q]=4$, fix any irrational $0<a<1$ in $K$. The infimum of
common closed radii supporting the lower mechanical record of slope
$a$ on two selected return words is exactly the first infinite-orbit
radius $F$. The [main module](../../TDCSG/CriticalRadius/QuarticTracks.lean)
proves `mixed` for signed blocks and `equal` for chronological letters
at $5,8,10,12$. In the latter cases `algebraic` gives a nonempty set
with algebraic infimum. For unequal orders the equality transfers
the algebraicity question to $F$.

In fact `above` starts at **any** seed $p$ with infinite orbit at $r$.
At every $s>r$ it gives one pair of words and a nonzero displacement
$d$. For every phase $x$, return $j$ starts at $p+\{x+ja\}d$, where braces denote fractional part.
Both words are active at every site. The selected word translates by
$ad$ or $(a-1)d$ according to the bit. This concerns selected returns,
with no first-visit requirement. Applying the theorem at an intermediate
radius gives a common positive margin. Conversely `first_le` uses
[strict rephasing](critical-sturmian-strict.md) for the original orders.

## How a short pair is obtained

1. For reachable frames $z\mapsto uz+b$ and $z\mapsto uz+c$ with the
   same linear part, take the seed shift $(b-c)/u$. The
   [frame argument](../../TDCSG/CriticalRadius/QuarticTracksShifts.lean)
   gives arbitrarily short nonzero shifts by a finite grid on the
   offsets. Each shift is a cyclotomic integer. To take the step from
   $p+y$, replay the first path there and undo the second path from
   the common image. If both shifted seeds are within $R$ of $p$,
   radius $r+R$ suffices.
2. Let $V$ be the rational span of shifts of length at most $\delta$.
   Put $W=V\cap aV$. If $3\dim V>2\dim(V+aV)$, then
   $2\dim W>\dim V$. Since $W+aW\subseteq aV$, the intersection
   $W\cap aW$ contains a nonzero $a^2x$ with $x,ax,a^2x\in V$.
   See [RankTest.triple](../../TDCSG/CriticalRadius/QuarticTracksRank.lean).
   At degree four, [span separation](critical-frame-rate.md) excludes
   rational rank one and a rational plane with two linearly independent
   real directions. In the remaining rank-two case, $V+aV$ lies on one
   real line. Rotating the line by the primitive root shows that its
   rational dimension inside $K$ is at most two. This proves the
   strict inequality in every case.
3. Choose a basis from the shifts and clear the three denominators.
   The integer span now contains $x,ax,a^2x$ after a common scaling.
   Density of $\mathbb Z+\mathbb Za$ supplies arbitrarily small
   nonzero $d=(i+ja)x$ with $d,ad$ in that integer span.
   For each desired translation $z=ad,(a-1)d$, the
   [rounding lemma](../../TDCSG/CriticalRadius/QuarticTracksRound.lean)
   propagates reachability inside radius $\|z\|+\sum_v\|v\|$ in
   seed coordinates. Round along the segment of coefficients. At a
   fixed parameter two roundings within strict distance one in each
   coordinate connect by single steps. Connectedness propagates the
   property to the final integer coefficients.
4. With $\|d\|<\delta$, the basis costs at most $\varphi(N)\delta$
   and the final translation at most $\delta$. Allow another $\delta$
   to reuse both words on the entire ball about $p$. Thus
   `words_of_triple` needs only $s-r\ge(\varphi(N)+2)\delta$.
   This bounds the excursion independently of the repetition counts.

**Limits.** The words may change with $s$. At $F$,
`endpoint_iff` equates mixed feasibility to a uniform conjugate bound
on prefix offsets of arbitrarily close [competitors](critical-spelling-reduction.md).
Attainment remains open. At seven, `seven_of_rank` needs rank at
least five for the shifts at every scale at one critical seed.
Alternatively `equal_of_line` suffices if each rational span contains
a line over the real part of $K$. Neither condition has been established
at the sevenfold threshold. The next test is to detect such a line
when the rank is three or four.

**Background.** [Hearn et al.](https://arxiv.org/abs/2302.12950)
introduce the disk action. [Akiyama, §1](https://arxiv.org/pdf/2103.13619)
gives the mechanical coding. For related bounds on partial sums of
reordered zero-sum families see [Bárány](https://arxiv.org/abs/2308.10102).
The finite-step proof here extends the project's
[three-displacement rounding](../../TDCSG/ForMathlib/BoundedSteps.lean).

**Checks.** The [script](../../scripts/critical-radius/QuarticTracks.lean) tests a
specific irrational field slope at each of the four equal and seven
unordered mixed pairs, a common margin, a denominator, the endpoint
criterion, slope exclusion and the strict rank test. It prints the axioms.

```sh
lake build TDCSG.CriticalRadius.QuarticTracks
lake env lean scripts/critical-radius/QuarticTracks.lean
```
