# Finite disk records identify bounded arrivals

Eric Vergo, OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use closed disks centered at $-1$ and $1$, with a common radius $r$ and rotation order $n$.
A signed letter reports whether its current position lies in the letter's disk,
then applies the physical turn. Center and rim hits report true and idle turns report
false. The candidate sites are arrivals from the midpoint $0$. The setup uses
the closed-disk model of [Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950)
and the repository's [membership records](../../TDCSG/Walls/ScanBasic.lean).

## A pair of distinguishing words

Take routes $u$ and $v$ from $0$ to distinct candidates $x$ and $y$. Start both
experiments with $u^{-1}$, which sends the pair to $0,z$ with $z\ne0$. In
chronological order, write $w=vu^{-1}$, so $w(0)=z$. Put $Q=w^{-1}\overline w$,
where the bar exchanges the two centers and keeps each letter's sign.

Suppose the records on $Q^k$ and $\overline{Q^k}$ agree between $0$ and $z$. Simultaneous
center swap and seed negation preserve the record, so $z$ and $-z$ have the same
record on $Q^k$. The branch of $Q$ at $z$ sends $z$ to $-z$. It has identity
linear part because the active part of $w^{-1}$ retraces the active part of $w$,
and the active part of $\overline w$ uses the same signed factors as $w$.
This branch is translation by $-2z$. Every consecutive block from $z$ has the
first block's record, since $Q$ takes $z$ to the other seed $-z$ and equality of
the two long records aligns each block with its successor. Consequently
$Q^k(z)=(1-2k)z$. Every arrival remains within norm $r+1$ for $r\ge1$,
so either $u^{-1}Q^k$ or $u^{-1}\overline{Q^k}$ separates the pair whenever
$(2k-1)|z|>r+1$. Each word has length $|u|+2k(|u|+|v|)$.

The isometry and branch calculations are in
[SwapTranscriptBasic.lean](../../TDCSG/Walls/SwapTranscriptBasic.lean).
In [SwapTranscript.lean](../../TDCSG/Walls/SwapTranscript.lean),
`two_probes` gives the two prescribed words,
`exists_distinguishing_word` separates the whole zero orbit pointwise, and
`exists_uniform_depth` gives a common finite depth for each fixed arrival
budget, for every equal order and every $r\ge1$.

## Fivefold depth and the cost of a collision

At order five and $r=5/2$, suppose both route lengths are at most $L$.
The conjugate-norm estimate applied to $z$ and $0$ gives $1\le4L|z|$ since
$z$ has a route of length at most $2L$. Taking $k=7L+1$ gives
$(2k-1)|z|\ge7/2+|z|>7/2$. Both prescribed words therefore have length
at most $D=28L^2+5L$. The complete record at that single depth is injective
on the budget-$L$ arrivals. For a fixed list of $m$ such candidates, one
returning experiment of length at most $2m^2D$ suffices. It concatenates
a separating word and its retracing for each ordered pair. The length
bound for the two pair-specific probes counts letters along each probe.
The bound for the returning experiment counts every letter including retracing.
See `PricedEdge.endpoint_separation`,
`distinguishing_word_five_halves`, `same_five_halves_iff`, and
`exists_returning_word_five_halves`. [Conjugate-norm estimate](../../TDCSG/Walls/PricedEdgeBasic.lean)

For a list of $m>0$ distinct arrivals, [refining the classes](joint-probe.md)
that remain indistinguishable takes at most $m-1$ tests. A translation
net on an open patch also gives a linear bound on pair depth with
an existential constant. Together these bounds give returning cost
at most $2(m-1)\min(CL,28L^2+5L)$.

The stability inequality $550(L+N+1)^2\operatorname{dist}(x,y)<1$ from
`PricedEdge.same_of_depthImage` ensures identical depth-$N$ records near
an arrival $x$. For a placed side, its golden shifts can preserve both
endpoint records at any fixed depth and the same transport. For the specific
depth $D$ above, every distinct shifted endpoint that matches the record
of an arrival costing at most $L$ must itself cost more than $L$.
`cost_gt_of_same_five_halves` proves that implication, and
`SwapTranscriptCheck.collision_exceeds_budget` applies it to both endpoints.
`PricedEdge.shifted_zeroCost_scale` gives the growing lower bound along the
shifts. The next tests are the optimal worst-case depth in $L$ and the least
returning schedule length for actual finite crops. A selection rule for
Penrose incidences from the identified sites remains open.
[Placed-edge construction](../../TDCSG/Walls/PricedEdge.lean)

The [downstream script](../../scripts/walls/SwapTranscript.lean) checks the order-two
tangent-disk control, a route with an idle turn, the prescribed pair of probes,
and a returning experiment for $0$ and $\zeta-1$.
