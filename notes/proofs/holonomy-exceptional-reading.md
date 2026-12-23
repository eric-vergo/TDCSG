# Exceptional weights for real character readings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Every inequivalent pair has **finitely many ties, all algebraic
irrationals**. Yet for every $k$ and $0\le a<1$, two inequivalent
principal rows can tie at $k$ distinct weights in $(a,1)$. One can
even prescribe their initial divisibility tests independently.

For a Dirichlet character $\chi$ at positive level $N$, the reading is
$$
R_\chi(r)=\operatorname{Re}\sum_{j\ge1}\chi(j)r^j,\qquad 0<r<1.
$$
Equality of rows allows one global conjugation and includes zeros.
These are ordinary generating functions. Dirichlet series have
weights $j^{-s}$.

## One pair

Write $B_\chi(X)=\sum_{j=1}^N\operatorname{Re}\chi(j)X^{j-1}$.
The [period identity](../../TDCSG/Continuation/ExceptionalReadingBasic.lean)
gives $(1-r^N)R_\chi(r)=rB_\chi(r)$. For a second row $\psi$ at level
$M$, the exceptional arguments are precisely the interior roots of
$$
B_\chi(X)(1-X^M)-B_\psi(X)(1-X^N).
$$
The coefficients are real algebraic numbers. By [rational recovery](holonomy-full-trace.md)
the polynomial is nonzero at one half for inequivalent rows, and
every rational interior weight separates them. The degree is below
$N+M$, so there are fewer than $N+M$ distinct ties.
See `comparison_eq_zero`, `comparison_ne_zero`, `finite_ties` and
`algebraic_irrational` in `TDCSG.Continuation.ExceptionalReading`.

In particular, one transcendental interior weight separates all rows
up to global conjugation. The union of the exceptional sets is
countable and has infinitely many points in every $(a,1)$.
The [public checks](../../scripts/continuation/ExceptionalReading.lean) prove
`transcendental_reading_iff` and `global_size` and verify a
[fixed-level collision](holonomy-rational-row.md) at level 24.

## How to force repeated crossings

Let $P_n$ denote the principal reading and $D_n=\varphi(n)/n$
the proportion of units. Two [estimates](../../TDCSG/Continuation/ExceptionalReadingPrincipal.lean)
control different parts of the interval.

1. If the two rows agree through index $R$, then
   $|P_n(r)-P_m(r)|\le r^{R+1}/(1-r)$ by `tail_bound`. This preserves
   every strict comparison at a fixed finite list of weights when
   only sufficiently large prime factors are added.
2. As $r$ increases to one, $(1-r)P_n(r)\to D_n$ by `tendsto_density`.
   Divide the period numerator by $1+r+\cdots+r^{n-1}$.
   Thus the larger density eventually gives the larger reading.

To reduce $D_n$, multiply $n$ by a block of distinct primes exceeding
both $n$ and a chosen cutoff. [Mathlib’s finite prime estimate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumPrimeReciprocals.html#one_half_le_sum_primes_ge_one_div)
gives a block with $\sum_p1/p\ge1/2$. Since
$(1+\sum_p1/p)\prod_p(1-1/p)\le1$, each block reduces the density
by a factor at most $2/3$. Iterating [this sieve](../../TDCSG/Continuation/ExceptionalReadingSieve.lean)
gives `thin_units`.

Start with any positive levels $u,v$, even equal ones. Reduce the
second density until the first row leads near one. At each step
reduce the leading row’s density below the other one while retaining
all old strict signs. Add a new sample farther right. Its sign
reverses the previous comparison. [The induction](../../TDCSG/Continuation/ExceptionalReading.lean)
in `alternating_prescribed` produces $k+1$ samples. Continuity supplies
a tie in each of the $k$ disjoint open gaps in `unbounded_prescribed`.
For any cutoff $B$, the final levels $n,m$ refine $u,v$ respectively.
For each $1\le i\le B$, `Refines.tests` preserves both $i\mid u$
and $\gcd(i,u)=1$ as truth values, and likewise for $v$.

## Exact controls and limits

For $g_d(r)=r^d/(1-r^d)$, [inclusion-exclusion](../../TDCSG/Continuation/ExceptionalReadingExample.lean)
gives $P_5-P_{77}=g_7+g_{11}-g_{77}-g_5$. The signs at $9/10$ and
$19/20$ are negative and positive. For $P_{105}-P_{22}$ the signs
at $0.88,0.90,0.97,0.98$ are $+,-,-,+$. The [checks](../../scripts/continuation/ExceptionalReading.lean)
use the identity $P_{pn}(r)=P_n(r)-P_n(r^p)$ for a prime $p$ coprime
to $n$. These two sign changes give existence. The
[independent coefficient proof](../../scripts/reviews/PrimeReadingsReview.lean)
gives **exactly two** ties for $105$ versus $22$ in $(0,1)$,
one in $(0.88,0.89)$ and one in $(0.97,0.98)$. After clearing the
denominators and putting $r=1/(1+t)$, the coefficient sequence
has exactly two sign changes. Descartes' rule bounds the number
of positive roots by two. The [review](referee-report-prime-readings.md)
also gives a written argument that both roots are simple.

Thus a one-crossing rule fails even for principal rows. No fixed
number of arbitrary distinct real samples guarantees recovery as
the levels vary. The witnesses choose the sample points along with
the levels. A prescribed rational sample still separates every
inequivalent pair. In the other direction, `five_hidden` shows how
to conceal divisibility of the level by five, relevant to tests of
fivefold contact. No geometric realization is assumed.

The [algebraic degree argument](holonomy-reading-norm.md) suggests
asking how many crossings a level cap permits and how small a gap
remains at a nearby rational sample. The construction supplies
neither optimal level costs nor a precision bound at general
rationals. Next, test whether three crossings occur with both
levels squarefree and below $10^4$.

For related work, [Chidambaram, Mináč, Nguyen and Tân](https://arxiv.org/abs/2307.14896)
study factors of individual principal period polynomials.
[Klurman, Lamzouri and Munsch](https://arxiv.org/abs/2403.02195)
study real zeros for quadratic characters. Here the polynomial compares
two complete periodic readings.

## Replay

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Continuation.ExceptionalReading TDCSG.Continuation
lake env lean scripts/continuation/ExceptionalReading.lean
```

The checks use only `propext`, `Classical.choice` and `Quot.sound`.
