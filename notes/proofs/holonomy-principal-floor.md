# The first possible tie between principal rows

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a positive level $n$, read $R_n(x)=\sum_{i\ge1,\ (i,n)=1}x^i$ at
$0<x<1$. The set of weights where two different principal rows agree
has **infimum $a$ and no minimum**. The number $a$ is the unique solution in
$(0,1)$ of
$$
F(a)=\frac{a}{1-a^2},\qquad F(x)=\sum_{j\ge0}x^{2^j},
\qquad 0.758651<a<0.758652.
$$
At every $0<x\le a$, equality of readings is equivalent to equality of
the sets of prime divisors of the levels. The weight $x$ belongs to an
ordinary generating series. No disk radius enters the comparison.

[PrincipalFloor.lean](../../TDCSG/Continuation/PrincipalFloor.lean) proves
`sharp`, `sInf_collisions` and `principal_eq_iff` in
`TDCSG.Continuation.PrincipalFloor`. The definition of
[`collision`](../../TDCSG/Continuation/PrincipalFloorSharp.lean) requires
positive levels, inequivalent rows and membership in the actual
[exceptional set](holonomy-exceptional-reading.md).

## Why the infimum is sharp

For $n$ odd and $m$ even, $R_n$ contains every power of two and a prime
larger than $n+1$. Also $R_m\le R_2=x/(1-x^2)$. Hence
$$
R_n(x)-R_m(x)> F(x)-R_2(x).
$$
Take $n_B$ to be the product of the odd primes through $B$. Up to $B$
its surviving indices are exactly the powers of two. The geometric tail
gives $0<R_{n_B}(x)-F(x)\le x^{B+1}/(1-x)$.
See [`envelope` and `oddLevel_gap`](../../TDCSG/Continuation/PrincipalFloorEnvelope.lean).

For $d_k=2^{k+2}$, subtract two shifted tails of $F$ to obtain
$$
\frac{1+x}{x^2}\left(F(x)-R_2(x)\right)
=1-\sum_{k\ge0}x^{d_k}\sum_{i=0}^{d_k-3} x^i .
$$
Every block increases strictly throughout $(0,1)$. The
[series proof](../../TDCSG/Continuation/PrincipalFloorSeries.lean)
uses six terms and a geometric tail for the bracket. For every $a<y<1$,
all sufficiently large $B$ therefore give $R_{n_B}(y)<R_2(y)$.
The reverse strict inequality holds at $a$, forcing an actual tie in
$(a,y)$ by [`eventually_crossing`](../../TDCSG/Continuation/PrincipalFloorSharp.lean).

## Why equal parity of the levels gives no earlier tie

The [first differing index](../../TDCSG/Continuation/PrincipalFloorParityBasic.lean)
is prime. Orient the difference to keep that prime $p$ on the left.
When $p=3$, remove even indices. Keep $3,9$ and bound possible losses
by $5,7$ followed by steps of six. When $p>3$, remove multiples of two
and three. Keep $p$. The two progressions of possible losses begin at
offsets at least two and six. After removing a positive factor the
[lower bounds](../../TDCSG/Continuation/PrincipalFloorParityBound.lean) are
$1-x^2-x^4-x^{12}$ and $1-x^2-2x^6$, respectively. Both are positive
through $19/25$.

If a removed prime $q$ divides neither level, deleting its multiples
replaces the difference $D(x)$ by $D(x)-D(x^q)$. Positivity of this
difference makes $D(x^{q^k})$ strictly decreasing to zero. If $q$
divides both levels the deletion changes nothing. Restoring the
indices gives [`same_parity`](../../TDCSG/Continuation/PrincipalFloorParity.lean).

## Checks and scope

[The examples](../../scripts/continuation/PrincipalFloor.lean) put a tie of
$58644190679703485491635$ and $2$ strictly between $a$ and $0.758652$.
The pairs $385,3$ and $143,7$ tie above $19/25$. Levels $2,64$ agree
at $a$ because they have the same support.

The [price of approaching the threshold](continuation-price-floor.md)
can be measured in level or degree. The first six powers of two
suffice to certify both sharp minima at the cutoff $0.758652$.

The finite period numerators are
[principal Fekete polynomials](https://arxiv.org/abs/2307.14896).
**The infimum is transcendental.** The
[series theorem](../../TDCSG/Continuation/MahlerValue.lean)
proves transcendence of $F(x)$ at every real algebraic $0<x<1$.
Otherwise the [height bound](holonomy-mahler-height.md) and finite
cancellation would force a nonzero polynomial relation on the power
orbit, which [tail rigidity](holonomy-mahler-tail.md) excludes for
the summand $X$. If $a$ were algebraic then $a/(1-a^2)$ would be
algebraic. This would contradict the equation for $F(a)$.
The unconditional Lean result is `PrincipalFloor.transcendental_threshold`.
For the classical theorem including complex arguments see
[Adamczewski, *Mahler’s Method*, Theorem 0.1](https://ems.press/content/book-chapter-files/27395?nt=1).

~~~sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Continuation.PrincipalFloor TDCSG.Continuation
lake env lean scripts/continuation/PrincipalFloor.lean
~~~
