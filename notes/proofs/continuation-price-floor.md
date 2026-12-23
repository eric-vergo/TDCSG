# The smallest levels for a principal tie below 0.758652

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For positive levels $n,m$, write $P_n(x)=\sum_{i\ge1,\ (i,n)=1}x^i$.
A principal tie is an agreement $P_n(x)=P_m(x)$ at $0<x<1$ between
levels with different prime supports. Among all such ties below
$u=0.758652$, the minimum of the larger level is
**307,444,891,294,245,705**. The minimum of the larger cyclotomic field
degree is **85,287,729,364,992,000**. The same pair attains both minima.
[Lean statements](../../TDCSG/Continuation/PriceFloor.lean)

Let $L$ be the product of the odd primes through 47. The attaining pair
is $(L,2)$. At every tie through $u$, up to exchanging the levels,
$L\mid n$, $2\mid m$, and $\gcd(L,m)=1$. Divisibility by $L$ forces
$n\ge L$ and $\varphi(L)\mid\varphi(n)$. The degree of the level-$n$
cyclotomic field is $\varphi(n)$.
[Cyclotomic degree formula](https://math.ucla.edu/~sharifi/notes/algnum-ch03.html)

## Exact certificates

Let $F(x)=\sum_{j\ge0}x^{2^j}$ and $D(x)=x/(1-x^2)-F(x)$. The
unattained infimum $t$ satisfies $D(t)=0$ and $l<t<u$ with $l=0.758651$.
The rescaled gap $(1+x)D(x)/x^2$ is positive and increasing on
$(t,1)$. The factor $x^2/(1+x)$ also increases there, so $D(x)$
increases on that interval.
[Principal threshold proof](holonomy-principal-floor.md)

The six terms with exponents $1,2,4,8,16,32$ and the tail bound
$u^{64}/(1-u)$ give the two exact comparisons
$$
\frac{u^{53}}{1-u}<D(u)<l^{47}.
$$
At a tie $x\le u$, the levels have opposite parity. Orient the odd
level as $n$ and the even level as $m$. The two nonnegative deviations
$P_n(x)-F(x)$ and $P_2(x)-P_m(x)$ sum to $D(x)$.
A differing digit at an index $i\le47$ in either deviation would cost
at least $x^{47}$. But $D(x)\le D(u)<l^{47}<x^{47}$. The odd row
therefore excludes all odd primes through 47 and the even row retains
them. [Prefix comparison](../../TDCSG/Continuation/ResolutionBounds.lean)

For attainment, the odd prime product through 52 is also $L$.
Its row agrees with $F$ through index 52, so
$P_L(u)-F(u)\le u^{53}/(1-u)<D(u)$. At $t$, $P_L(t)>F(t)=P_2(t)$
because the row of $L$ includes a prime larger than $L$.
Continuity gives a tie strictly between $t$ and $u$.
The degree calculation multiplies $p-1$ over the 14 prime factors
of $L$. The other degree is $\varphi(2)=1$.
[Rational comparisons and product proof](../../TDCSG/Continuation/PriceFloorBounds.lean)

## Scope and replay

The weight $x$ belongs to the principal generating series. The
numerator over one period is a principal Fekete polynomial.
The cyclotomic degrees belong to the two levels. Disk access and orbit
thresholds concern radii governing legal turns.
[Principal Fekete polynomials](https://arxiv.org/abs/2307.14896)

`least_max_level` and `least_max_degree` prove the two minima.
`level_divisibility` includes equality at the upper cutoff.
The replay verifies the prime list and the attaining pair's algebraic
irrational tie. The smaller pair $(111546435,2)$ has a tie in
$(0.758652,19/25)$. The axiom checks report only `propext`,
`Classical.choice` and `Quot.sound`.
[Replay script](../../scripts/continuation/PriceFloor.lean)

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Continuation.PriceFloor
lake env lean scripts/continuation/PriceFloor.lean
~~~
