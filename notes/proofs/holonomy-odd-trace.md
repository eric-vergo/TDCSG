# A real half-weight reading for odd-order characters

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $χ,ψ$ be Dirichlet characters of arbitrary positive levels. If their
orders are odd, then
$$
\operatorname{Re}\sum_{j\ge1}χ(j)2^{-j}
=\operatorname{Re}\sum_{j\ge1}ψ(j)2^{-j}
\quad\Longleftrightarrow\quad
(\forall j,\ χ(j)=ψ(j))\ \lor\ (\forall j,\ χ(j)=\overline{ψ(j)}).
$$
The row includes zeros. There is one choice of conjugation for the entire
row. [OddTrace.lean](../../TDCSG/Continuation/OddTrace.lean) proves
`RealThermal.Half.OddTrace.odd_order_iff`. The equivalent alphabet
form in `kernel_eq_iff` and `series_eq_iff` asks that all nonzero values
be $m$-th roots for one odd $m$. The product of the orders works.

## Separating an inverse pair

A [test](../../TDCSG/Continuation/OddTraceModes.lean) $f$ takes values
in $\{-1,0,1\}$ and vanishes at zero. On the roots it is a linear
combination of powers $z^k$ with $\gcd(k,m)=1$. We require its support
to miss its inverse, so $f(z)+f(\bar z)$ still has magnitude at most one.

On a prime power $p^e$, subtract the indicator of $b$ from that of $a$
with $a^p=b^p$. The Fourier coefficients at multiples of $p$ vanish.
For $a^3\ne1$, choose $b=a^2$ if $a^p=1$, and otherwise multiply $a$
by a primitive $p$-th root. Both choices keep the support disjoint
from its inverse. For coprime factors $r,s$ use $f(z^s)g(z^r)$.
The frequencies $sk+r\ell$ remain coprime to $rs$.

If an $m$-th root $x$ satisfies $x^3\ne1$, one prime-power component
is non-cubic. On it the test
can meet at most one orientation of a proposed rival $y$. On the
remaining factors choose a test taking value one at the target and
zero at that orientation if the components differ. Here each prime
cycle offers at least two choices of the subtracted point. This gives
[exists_test](../../TDCSG/Continuation/OddTraceSeparation.lean), which
separates $x$ from any rival outside $\{x,\bar x\}$, including zero.
Compare the cuboid criterion for cyclotomic divisibility in
[Łaba and Londner, Proposition 5.5](https://arxiv.org/pdf/2106.14042#page=22).
The Lean proof constructs the required tests directly.

## From the reading to the row

Write $T(z)=z+\bar z$. Clearing a common period gives a rational
polynomial identity at a primitive $m$-th root. It holds at every
primitive power by the cyclotomic minimal polynomial. Linear
combination gives the same identity with $T$ replaced by the
symmetrized test. Both characters take value one at $-1$. Reflection
therefore preserves the projected rows. The last term vanishes,
even at level one, since the test vanishes at both zero and one.
[obs_eq](../../TDCSG/Continuation/OddTraceCarry.lean) now applies
[reflected_rigid](../../TDCSG/Continuation/RationalRowHalf.lean) to
recover each projected digit.

Suppose $z=χ(g)$ is nonzero and $z^3\ne1$. The test determines its
inverse pair. If $x=χ(i)$ satisfies $x^3=1$, then $zx$ and $z^2x$
are non-cubic since the order is odd. The two product indices recover
$$
T(x)=T(z)T(zx)-T(z^2x).
$$
This works from either row, so it detects a cubic value facing zero
as well. [Product traces](../../TDCSG/Continuation/RealThermalBlock.lean)
force one global orientation. If neither row has a non-cubic root,
the [integral trace theorem](../../TDCSG/Continuation/HalfCertificate.lean)
applies directly.

## Controls and limits

[Downstream checks](../../scripts/OddTrace.lean) prove that at levels
11, 29, 19 and 31 there exist characters of orders 5, 7, 9 and 15
respectively whose distinct inverses tie and whose squares give
different readings. They also check a non-tie across 11 and 29 and
a tie across 11 and 121 from the same row. For inequivalent odd-order
rows, the [degree-sensitive gap](holonomy-reading-norm.md) now applies.
The classification alone gives no uniform error tolerance.

**Proposed extension, unverified.** For orders dividing $2m$, $m$ odd,
and equal signs at $-1$, try $z^m f(z^2)$ on support. Its frequencies
$m+2k$ are coprime to $2m$. At index $i^2$ the sign disappears, so
the odd-order tests could recover $χ(i)^4$ up to inversion when
$χ(i)^2$ is non-cubic. Squaring is bijective on the odd-order roots.
At $i$ a nonzero symmetrized test should then determine the missing
sign. Check the reduction to sixth roots for the remaining digits.
Opposite signs change the reflected difference to a sum and require
a separate argument.

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Continuation
LEAN_NUM_THREADS=2 lake env lean scripts/OddTrace.lean
```
