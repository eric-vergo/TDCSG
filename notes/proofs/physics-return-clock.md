# Arithmetic clocks from an exact doubling orbit

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On one positive contracting doubling orbit, a single reflected cut
with a normalized analytic clock gives completely multiplicative
coefficients only at the half, quarter and sixth cuts. Mixing cuts
with nonnegative weights adds two possibilities,
the equal-weight pairs at $1/10,3/10$ and $1/12,5/12$.
The [unit subgroup classification](#fermat-cm-comparison) also
follows from earlier work on complex multiplication (CM). The
Fourier proof below is independent of that comparison.
[Independent review](referee-report-clock-multiset.md)

An interior cut with reflected index $0<a\le M/2$ gives
$$
 E(v)=\frac{P_a^{(M)}(v)-1}{4},\qquad
 P_a^{(M)}(v)=\frac{v^a+v^{M-a}}{1+v^M},\qquad
 v=w^2,\quad w=\frac{1+iz}{1-iz}.
$$
The geometric series of the finite resolvent gives the actual centered
even records near $z=0$. The fraction continues that germ toward $w=0$.
The even substitution $z^2\mapsto 4z^2/(1-z^2)^2$ sends $w$ to $w^2$
on the real interval $0<w<1$, as checked by
[`parameter_square`](../../TDCSG/Physics/ReturnClock.lean).
[Finite resolvent](holonomy-return-resolvent.md) ·
[Marked returns](physics-marked-returns.md) · [Dyadic substitution](physics-dyadic-return.md)

## What one orbit determines

Give the observer one interior cut, bases $0<w,t<1$, and a normalized
real analytic germ $H$ with $H(0)=0$ and $H'(0)=1$. Require the exact
agreement $A+B E(w^{2\cdot 2^j})=H(t^{2^j})$ for all sufficiently large
$j$, with common real offset $A$ and gain $B\ne0$. The same conclusion
holds if the supplied readings are expressed directly as the finite
matrix inverse in the Cayley coordinate.

First take the limit to get $A=B/4$. Put $d=2$ at the midpoint and $d=1$
elsewhere. The leading terms on the two sides are $A d\,(w^{2a})^{2^j}$
and $t^{2^j}$. A ratio of two positive bases to the power $2^j$ can
converge to a finite nonzero value only when the bases coincide. Thus
$t=w^{2a}$ and $A=1/d$. Away from the midpoint the residual $H(x)-x$
along the sequence has leading scale $(w^{2(M-a)})^{2^j}$ and leading
coefficient one. Its nonzero analytic order $k$ forces
$ak=M-a$ by the same base comparison. The midpoint already has $M=2a$.
Writing $q=M/a$, the identity theorem at zero determines
$$
 H(x)=\frac{x+x^{q-1}}{d(1+x^q)}.
$$
Conversely, substitution verifies exact agreement for every subdivision
$M=aq$ with $q\ge2$, using the forced offset, gain and base.

Lean proves these forced parameters and the germ in
[`reading_rigidity`](../../TDCSG/Physics/ReturnClock.lean).
The same argument applies to any common sequence of exponents tending
to infinity. Analyticity and normalization at the contracting end and the
common exact exponent law are observer constraints. The physical record
series is used through its rational continuation. This argument only
uses the real contracting interval and exact readings.

## Single cuts

The normalized coefficient table is supported at $\pm1$ modulo $q$,
with sign reversal under translation by $q$. If it is completely
multiplicative, $c(2)=0$ follows from comparing $c(2(1+q))$ with $c(2)$.
Then $q$ must be even since $c(1+q)=-1$. Every unit modulo $2q$ must have
nonzero value, by multiplication by an inverse. For even $q\ge8$ there
is a unit strictly between $1$ and $q-1$. Use $r=q/2-1$ when $4\mid q$,
and $r=q/2-2$ otherwise. In either case $r$ is odd and $q-2r$ is a
power of two. Hence $r$ is coprime to $2q$, although it has value zero.
The remaining values $q=2,4,6$ give $\chi_{-4}$, $\chi_{-8}$ and
$\chi_{-4}$ restricted to the units modulo twelve. The last table
has conductor four. Lean proves the full criterion and connects the
ordinary series to the fraction. [Coefficient theorems](../../TDCSG/Physics/ReturnClockCoefficients.lean)

## Nonnegative mixtures

At fixed $M$, use the same observer equation, replacing $E(v)$ by
$\sum_a \lambda_a(P_a^{(M)}(v)-1)/4$ for interior cuts, with $v=w^2$,
$\lambda_a\ge0$ and $\sum_a\lambda_a>0$. Combine reflected cuts.
The offset must now be $A=B\sum_a\lambda_a/4$. In the numerator of
$\sum_a\lambda_a P_a^{(M)}(v)$ let $a_0$ be the least occupied
exponent and let $C$ be its positive coefficient. After the offset
cancels, the leading-term argument forces $t=v^{a_0}$ and $B/4=1/C$. The identity theorem in $v$ then identifies the rational
mixture with $H(v^{a_0})$ near zero. The first $M$ Taylor coefficients
of the fraction are precisely those of its numerator, so every occupied
exponent is a multiple of $a_0$. The symmetry includes $M-a_0$ and
therefore gives $a_0\mid M$. Write $q=M/a_0$ and
$$
 H(x)=\frac{\sum_{j=1}^{q-1} b_j x^j}{1+x^q},
 \qquad b_1=1,\quad b_j=b_{q-j}\ge0 .
$$
Each such numerator comes from the indicated cut weights. The midpoint
cut supplies its monomial twice, so its weight is halved.

Complete multiplicativity again gives $c(2)=0$ and even $q$.
A unit value is a real root of unity because the group of units is finite.
The first block has nonnegative coefficients, so the values on units are
$+1$ below $q$ and $-1$ above $q$. If an odd prime $p$ divides $q$,
put $r=q/p\ge2$ and $u=q+r+1$. Then $q<u<2q$ and
$p u=p+q(p+1)\equiv p\pmod{2q}$. Since $c(u)\le0$, the equality
$c(p)c(u)=c(p)$ forces $c(p)=0$. Every nonunit has a prime divisor
among these primes or two. Thus for a given mixture,
complete multiplicativity requires all three conditions. The number
$q$ must be even, the first block must be exactly the indicator
of the units there, and the lower-half units must form a subgroup.
Its index is two by $j\mapsto 2q-j$. Conversely, under these
conditions the sign on that subgroup and its other coset is a
group character. Extending it by zero gives
multiplicativity on all integers. Translation by $q$ preserves
coprimality since $q$ is even and switches the halves. The reflection
$j\mapsto q-j$ preserves lower-half coprimality. Lean proves the sign
reduction and the bounded rejection step for real tables in
[ReturnClockMixtures](../../TDCSG/Physics/ReturnClockMixtures.lean).
An [elementary size obstruction](holonomy-clock-classification.md)
in Lean classifies the normalized tables without a cutoff. It uses
pairs of lower units whose products land in the upper half.
[Independent review](referee-report-triangle-clock.md)

For example, at $q=10$ weights $1,2$ on cuts $1,3$ give
$c(3)^2=4$ and $c(9)=1$ despite the subgroup property. At $q=3$
the lower-half unit set modulo six is $\{1\}$, but translation by
three sends $1$ to the nonunit $4$.

### Global size bound

Put $N=2q$, $m=\varphi(N)$ and $F(r)=\sum_{j=0}^{N-1}c(j)e^{2\pi i rj/N}$.
For unit frequencies $F(r)=c(r)F(1)$ by permuting the residues.
Expanding the sum of $|F(r)|^2$ over all frequencies and summing the
geometric progression in $r$ gives $N\sum_j |c(j)|^2=Nm$. Hence
$|F(1)|\le\sqrt N$. The imaginary part gives the lower bound
$$
 |F(1)|\ge\sum_{j\text{ unit}} |\sin(2\pi j/N)|
 \ge\sum_{j\text{ unit}}\sin^2(2\pi j/N)=m/2-\mu(q).
$$
For the last step, $\sin^2\theta=(1-\cos 2\theta)/2$ and every
unit modulo even $q$ has two unit lifts modulo $2q$. The sum of the
primitive $q$th roots is $\mu(q)$ by grouping all roots by order and
Möbius inversion. This proves $m^2/N\le4(1+1/\sqrt N)^2<6$ if $N>60$.

To check the bound, write $N=2^k\prod p^e$ with $k\ge2$ and odd
$p$. The factor for two in $m^2/N$ is $2^{k-2}$, and each odd factor
$p^{e-1}(p-1)^2/p$ exceeds one. No $p\ge11$ is possible. Seven permits
only $N=28$, since its factor $36/7$ times the next possible factor
$4/3$ exceeds six. Five permits $20$ or $60$, since its factor $16/5$
can occur alone or with $4/3$ at three, but a second factor of two,
a higher prime power or seven would exceed the bound. Three alone
permits $12,24,36,48$, and the powers of two are $4,8,16$.
Every size in this check is at most $60$, a contradiction.

The following products exclude all remaining multiples of four through
$60$ outside the surviving list. Both factors are lower-half units,
and their product modulo $N$ is an upper-half unit.

| $N$ | Factors | Product modulo $N$ |
|---:|:---|---:|
| 16 | 3, 3 | 9 |
| 28 | 3, 5 | 15 |
| 32 | 3, 7 | 21 |
| 36 | 5, 5 | 25 |
| 40 | 3, 7 | 21 |
| 44 | 3, 9 | 27 |
| 48 | 5, 5 | 25 |
| 52 | 3, 9 | 27 |
| 56 | 3, 11 | 33 |
| 60 | 7, 7 | 49 |

The surviving sizes are as follows. Cut indices are after division by
$a_0$. The paired cuts have equal weights.

| $N$ | $q$ | Cuts | Coefficient table |
|---:|---:|:---|:---|
| 4 | 2 | 1 | $\chi_{-4}$ |
| 8 | 4 | 1 | $\chi_{-8}$ |
| 12 | 6 | 1 | $\chi_{-4}$ on units modulo twelve |
| 20 | 10 | 1, 3 | $\chi_{-20}$ |
| 24 | 12 | 1, 5 | $\chi_{-24}$ |

The signs on units at twenty equal $\chi_{-4}\chi_5$, and at
twenty-four equal $\chi_{-3}\chi_8$. Both are odd. For twenty, the
pairs $(1,11)$ and $(1,13)$ have opposite signs and are congruent
modulo ten and four respectively. For twenty-four use $(1,13)$ and
$(1,17)$ modulo twelve and eight respectively. These are all the
maximal proper divisor moduli in each case, so the characters are
primitive. For eight, $(1,5)$ excludes modulus four. For four,
$(1,3)$ excludes modulus two. Lean checks multiplicativity and the
ordinary sums at twenty and twenty-four, and supplies a unit of
value minus one congruent to one modulo each proper divisor.
The passage from arbitrary nonnegative cut mixtures to normalized
numerator coefficients, the global Fourier bound and the
identification with the named quadratic characters are written
proofs.

## Fermat CM comparison

The lower-half unit test is also a consequence of an existing
stabilizer calculation. For $4\mid N$, write $S$ for the lower-half
units. Its stabilizer $W=\{u:uS=S\}$ lies in $S$ since $1\in S$.
Thus $S$ is a subgroup exactly when $|W|=\varphi(N)/2$.
[Gallese, Goodson and Lombardo, Lemmas 3.1.3 and 3.2.1](https://arxiv.org/pdf/2405.20394#page=16)
identify this set for $y^2=x^N+1$ and give $|W|=1$ at four,
$4$ at $20,24,60$ and $2$ otherwise for multiples of four.
They cite [Gannon, Lemma 5](https://www.numdam.org/item/AIHPA_1996__65_1_15_0.pdf#page=14)
for even moduli. At sixty there are eight lower-half units. In
the size-two case $\varphi(N)=4$ allows only $8,12$ among
multiples of four by the prime-power product. This recovers the
same five sizes. The clock argument explains which cuts and which
calibration lead to this test.

Chong Hai Lim gives the CM type of the new part of a cyclic Fermat
quotient as the unit residues $j$ where the least positive residues
of the three entries multiplied by $j$ add to $N$. For $(1,1,-2)$, whose third residue is $N-2$,
the sum is $N$ exactly when
$j<N/2$, and $2N$ above $N/2$. Thus the CM type is the same lower-half
unit set. A CM type is a selection of one embedding from each
complex-conjugate pair. Here multiplication by a unit permutes
the embeddings. When the lower half is a subgroup it is its own
stabilizer, the type is induced from the imaginary quadratic fixed
field, and the new factor is isogenous over $\mathbb C$ to a power of
an elliptic curve with that CM. The fields for the table are
$\mathbb Q(i)$, $\mathbb Q(\sqrt{-2})$, $\mathbb Q(i)$,
$\mathbb Q(\sqrt{-5})$ and $\mathbb Q(\sqrt{-6})$ in order.
This is an external comparison. The stabilizer criterion for
the decomposition is [Aoki, Theorem 1.6](https://archive.mpim-bonn.mpg.de/id/eprint/1240/1/preprint_1989_82.pdf#page=13).
The work of Koblitz–Rohrlich and Aoki treats simplicity for broader
families of Fermat factors.
[Lim, p. 75](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FE2DD880F43EC60E59A5125CB081AAB3/S0027763000003901a.pdf/jacobian_of_a_cyclic_quotient_of_a_fermat_curve.pdf#page=3) ·
[Koblitz–Rohrlich](https://doi.org/10.4153/CJM-1978-099-6)

## Scope and reproduction

The exact doubling law and the ordinary analytic germ constrain the
arithmetic expansion. The observer still selects the cut or mixture,
assumes a normalized analytic model, and tests complete multiplicativity.
The Mellin or Dirichlet comparison uses the resulting coefficient
table as in [the return resolvent](holonomy-return-resolvent.md).
In direction 10 the recovered tables can feed the periodic Dirichlet
continuation. In direction 3 the nonnegative mixture weights give a
family of apertures. Complex bases already admit exact aliases. If
$\zeta$ is a root of unity of order $2^s$, the bases $t$ and
$\zeta t$ give identical arguments for $j\ge s$. At finite
precision, test whether the leading decay can still separate nearby
cut mixtures.

Build the public modules with
```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Physics.ReturnClock TDCSG.Physics.ReturnClockMixtures
```
