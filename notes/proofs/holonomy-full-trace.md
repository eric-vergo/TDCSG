# One real rational reading determines the character row

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $χ,ψ$ be Dirichlet characters at any positive levels $N,M$.
For **every rational** $0<r<1$,
$$
\operatorname{Re}\sum_{j\ge1}χ(j)r^j
=\operatorname{Re}\sum_{j\ge1}ψ(j)r^j
\quad\Longleftrightarrow\quad
(\forall j,\ χ(j)=ψ(j))\ \lor\ (\forall j,\ χ(j)=\overline{ψ(j)}).
$$
Conjugation is global. Zeros count, and different levels can represent
the same row. [FullTrace.lean](../../TDCSG/Continuation/FullTrace.lean)
proves `RealThermal.Half.FullTrace.rational_series_eq_iff` and
`rational_eq_iff`. The midpoint results `kernel_eq_iff` and
`series_eq_iff` remove all restrictions on character orders and signs.
Other rational arguments follow from [real recovery](holonomy-real-thermal.md).
These are geometric weights. For related finite period polynomials see
[Fekete polynomials of principal Dirichlet characters](https://arxiv.org/abs/2307.14896).

## The tests at one half

Call zero and the twelfth roots *small*. Take a common multiple of twelve
and both orders, written $m=qb$ with $q$ a power of two and $b$ odd.
A [good test](../../TDCSG/Continuation/FullTraceTests.lean) $f$ uses only
frequencies coprime to $m$, takes values in $\{-1,0,1\}$ and vanishes
on small digits. Its support misses its inverse, keeping
$f(z)+f(\bar z)$ bounded by one. Clearing a common period and applying
the cyclotomic minimal polynomial transfers a tie to every such test.

For $A=z^b$ use the difference of the indicators of $A,-A$.
Multiply by an [odd-order test](holonomy-odd-trace.md) on $B=z^q$.
If $A^4\ne1$ the first component supplies orientation. Otherwise
a non-small digit has $B^3\ne1$, so choose an oriented odd test
vanishing at every cube root. This detects every non-small digit.
To identify its inverse pair, `Same.resolve_iff` uses either agreement
of the tests on the $q$-th powers or integrality of the half-difference
of traces. Both resolve the odd component up to inversion. The signed
pair then recovers the remaining component.

## Why both signs work

All primitive frequencies are odd. For projected rows $x,y$, reflection
gives the [two carries](../../TDCSG/Continuation/FullTraceCarry.lean)
$$
F_i=2F_{i-1}+x_i-y_i,\qquad |F_i|<2,\qquad
2R_i=R_{i-1}+x_i\pm y_i,
$$
starting at zero. Equal character signs at $-1$ give minus. A first
difference would be even and strictly smaller than two in magnitude.
Thus all tests agree, including at $i^q$. If $z=χ(g)$ is non-small,
multiply any small nonzero digit $u$ by $z$ and $\bar z$.
Both products are non-small. With $T(z)=z+\bar z$, use
$T(z)T(u)=T(zu)+T(\bar z u)$ and $T(z)\ne0$.
The same argument from the other row detects a zero competitor.
Product traces force one orientation.

Opposite signs give plus. At two the tests agree by parity.
[Reversing the unprojected period](../../TDCSG/Continuation/FullTraceIntegral.lean)
also makes $(T(z)-T(w))/2$ integral for $z=χ(2),w=ψ(2)$.
For nonzero digits use
$z(T(z)-T(w))=(z-w)(z-\bar w)$.
A factor with unequal $q$-th powers cancels modulo two by the vanishing
geometric sum of the odd-order quotient. Cancelling both would make
$1/2$ integral. A zero competitor has the trace residue of one.
This proves agreement of the tests at four by squaring the recovered
pair, or by vanishing for two small digits.

Now `Carries.vanish` forces both projected digits at two to vanish.
The [induction](../../TDCSG/Continuation/FullTraceMixed.lean) handles
later even indices by multiplication. For odd $i>2$, the next index
is $2\cdot((i+1)/2)$ with both factors earlier, giving the required
agreement. Both rows are small and the
[twelfth-root theorem](holonomy-twelfth-carry.md) applies.
In particular a tie always implies equal signs by `sign_eq`.

## Controls and precision

For primitive $ζ$ of order five, **every good test at exponent 60**
agrees on $ζ$ and $-ζ^2$. Their fourth powers separate and the trace
half-difference fails integrality. This is a collision of individual
projected digits. [Downstream checks](../../scripts/continuation/FullTrace.lean)
also realize characters of orders 16 and 60 whose distinct inverses
tie and whose squares differ, plus an opposite-sign comparison at level 11.

For inequivalent rows at one half, `reading_gap` gives the
[degree-sensitive bound](holonomy-reading-norm.md) $H^{-d}$ for
$H=\operatorname{lcm}(2^N-1,2^M-1)$ and $d$ the degree of the
difference. A uniform positive gap is impossible since the
[principal comparison](holonomy-reading-precision.md) at levels one
and prime $p$ gives $1/(2^p-1)$. A next test is the minimum gap among
all inequivalent rows up to a level cap, allowing unrestricted orders.

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Continuation
LEAN_NUM_THREADS=2 lake env lean scripts/continuation/FullTrace.lean
LEAN_NUM_THREADS=2 lake env lean scripts/continuation/OddTrace.lean
```
