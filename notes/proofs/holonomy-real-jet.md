# How many real measurements determine a periodic Dirichlet series?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**A period of length $N$ takes exactly $N$ complex readings on the positive
real axis.** Read at any positive real points, allowing repeated points
by taking consecutive derivatives starting at order zero. At one begin
with the residue. The assertion is sharp for arbitrary complex tables.
It applies to a single entry of a [continued stride matrix](holonomy-stride-mellin.md).

The sharp theorem for distributed readings and different periods is a
**written proof**. The [Lean library](../../TDCSG/Continuation/RealJet.lean)
uses a separate single-centre proof. It checks the optimal count above
one, at the pole and for centered comparisons. With unknown mean in
the open strip it checks $2N-1$ readings. Neither result assumes any
information about zeros of individual $L$-functions.

## The data and the theorem

Write $L_a(s)=\sum_{n\ge1}a_n n^{-s}$ initially for $\Re s>1$, using
the [periodic continuation](holonomy-periodic-series.md) elsewhere.
For a table of period $N>0$ the residue at one is the mean of its $N$
entries. The analytic reading is $R_a(s)=(s-1)L_a(s)$, filled in by
that residue. A jet of length $m$ consists of derivatives of orders
$0,\ldots,m-1$. Away from one the product rule gives an invertible
triangular change between jets of $R_a$ and $L_a$. At one the data are
the Laurent coefficients of $L_a$ from power $-1$ through $m-2$, up
to factorials. A zero residue is a legitimate observation.

**Theorem.** Let $a,b$ have periods $N,M$, respectively. Set
$g=\gcd(N,M)$ and $D=N+M-g$. Unless $a_n=b_n$ for every $n$, the
difference $R_a-R_b$ has at most $D-1$ positive real zeros counted
with multiplicity. Thus jets at any finite list of distinct positive
real points with total length $D$ suffice, including lists meeting
both sides of the pole. This also applies to any element of the sum
of the two periodic spaces. That space has dimension $D$ over
$\mathbb C$ because the intersection consists of the $g$-periodic
sequences, by Bézout after extending periodically to the integers.
Fewer linear measurements leave a nonzero kernel. In particular this
is a sharp separation theorem for two proposed periods. A common
period gives $D=N$. If each possible period is at most $B$, use
$\max(1,2B-2)$, attained at $B,B-1$ for $B\ge2$.

## From a Mellin integral to a zero count

Put $F=L_a-L_b$ and $f(t)=\sum_{n\ge1}(a_n-b_n)e^{-nt}$ for $t>0$.
For $\Re s>1$ the Mellin integral of $f$ equals $\Gamma(s)F(s)$.
Interchange is justified by the absolutely converging series at
$\Re s$ and the gamma integral. The geometric block formula makes
$t f(t)$ analytic at zero. Both $f$ and $f'$ decay exponentially at
infinity. Integration by parts gives
$$
 H(s)=\int_0^\infty t^{s-1}h(t)\,dt
     =\Gamma(s)(s-1)F(s),\qquad h(t)=-(t f(t))'.
$$
The boundary term $t^{s-1}t f(t)$ vanishes for $\Re s>1$.
The integral of $h$ is holomorphic for $\Re s>0$, since $h=O(1)$
at zero and $O((1+t)e^{-t})$ at infinity. Every fixed power of
$\log t$ is locally uniformly admissible in this half-plane. Analytic
uniqueness therefore includes one after removal of the pole.

A continuous nonzero real kernel with $r$ sign changes and the preceding
bounds, allowing extra powers of $|\log t|$, gives at most $r$ real
Mellin zeros counting multiplicity on this interval. With no switch
the integral has strict sign. At a switch $t_0$, differentiate
$t_0^{-s}H(s)$. After removing the same nonvanishing exponential, the
new kernel is $h(t)\log(t/t_0)$, with one fewer switch. Rolle's theorem
with multiplicity proves the assertion by induction on $r$, applied to
any finite list of zeros. For complex tables choose a nonzero real
or imaginary coefficient component. Its analytic transform agrees
on the real axis with the corresponding component of $H$, including
all real derivatives. Every zero of $H$ forces at least the same
multiplicity for this real transform. The gamma factor has no positive
real zeros. It remains to control $h$ for a real nonzero difference.

## Why the derivative loses no dimension

Let $x=e^t>1$. Reverse the order of each block to get
$$
 f(t)=\frac{A(x)}{x^N-1}-\frac{B(x)}{x^M-1},
 \qquad A(x)=\sum_{j=1}^N a_jx^{N-j}
$$
and similarly for $B$. The common denominator
$Q=(x^N-1)(x^M-1)/(x^g-1)$ has degree $D$. Thus
$t f(t)=P(x)/W(x)$ with $\deg P<D$ and
$$
 W(x)=\frac{Q(x)}{\log x}
 =\sum_{i=0}^{M/g-1}\int_0^N x^{u+ig}\,du
 =\sum_{j=0}^{D-1} c_j\int_0^1 x^{j+r}\,dr .
$$
The integer $c_j$ counts the intervals $[ig,ig+N)$ covering $j$.
These weights are symmetric about $(D-1)/2$, positive with endpoints
one, and change by at most one per step. The polynomial $P$ cannot
vanish identically, by uniqueness of the ordinary power series in $1/x$.

We prove below that $W^{(k)}(x)>0$ for $0\le k\le D$. For any such
weight, $(P/W)'$ has at most $\deg P$ zeros on $x>1$. A nonzero
constant has none. Otherwise the zeros are those of
$P-WP'/W'$, whose derivative is $-W(P'/W')'$. Induct on the degree,
using $W'$ as the next weight, and apply Rolle's theorem. This also
proves that the derivative is not identically zero. Since
$d/dt=x\,d/dx$, the required bound on sign changes follows.

### Positivity of the weight derivatives

The following argument uses only the three weight properties above.
For $1\le k\le D$ and $0<r<1$ let
$$
 a_j^* = x^j\left|\prod_{i=0}^{k-1}(j+r-i)\right|.
$$
After dropping the common positive $x^{r-k}$, the integrand of the
$k$th derivative is the signed sum of $c_j a_j^*$. Terms $j\ge k-1$
are positive.

For $k<D$ compare every $j\le k-2$ with $k$. Cancelling factors
$1+r,\ldots,j+r$ and bounding the remaining factors gives
$$
 \frac{a_j^*}{a_k^*}
 =x^{j-k}\frac{r\prod_{i=1}^{k-j-1}(i-r)}
                  {\prod_{i=j+1}^k(i+r)}
 \le \frac{r(1-r)}{(k-j)\binom{k}{j}} .
$$
Since $c_j/c_k\le k-j+1$, the sum of these weighted ratios is at most
$\tfrac38\sum_{j=0}^{k-2}\binom{k}{j}^{-1}\le3/4$.
Here every interior binomial coefficient is at least $k$.
This proves strict positivity, also for the empty sum.

For $k=D$, put $n=k-1$. From the high end the signs alternate starting
positive. For $1\le j\le n$,
$$
 \frac{a_{n-j}^*}{a_n^*}
 =x^{-j}\prod_{i=1}^j\frac{i-r}{n+1-i+r}
 <\binom{n}{j}^{-1}.
$$
Each interior weight is at most $\min(j+1,n+1-j)$. In particular
$$
 \sum_{\substack{1\le j<n\\j\ {\rm odd}}}
 \frac{\min(j+1,n+1-j)}{\binom n j}\le 1 .
$$
For $n\ge2$ each summand is at most $2/n$. This holds at indices
$1,n-1$ by inspection, at $2,n-2$ for $n\ge4$ by $3/\binom n2\le2/n$,
and for $3\le j\le n-3$ by $\binom n3\ge n(n+2)/4$.
There are at most $n/2$ summands. For $n=0,1$ the sum is empty.

If $k$ is odd, all negative terms are interior and their total magnitude
is strictly smaller than the leading positive term. If $k$ is even,
pair terms $j,n-j$ using symmetry. For $0\le j<n/2$ the differences
$d_j=a_{n-j}^*-a_j^*$ are positive, since
$$
 \frac{a_{n-j}^*}{a_j^*}
 =x^{n-2j}\prod_{i=j+1}^{n-j}\frac{i+r}{i-r}>1 .
$$
This ratio decreases with $j$. Consequently
$d_j/d_0\le a_{n-j}^*/a_n^*$. The paired sum is
$\sum_{j<n/2}(-1)^j c_j d_j$, positive by the same interior bound.
Integration over $r$ proves the lemma. This completes the theorem.

## Single-centre proof in Lean

The independent proof uses the forward variable $q=e^{-t}$. The
[sign test](../../TDCSG/Continuation/RealJetMoments.lean) assumes a
continuous real density $v$ with absolutely integrable logarithmic
moments of orders below $d$, all zero. If $v(t)p(e^{-t})\ge0$ for a
real polynomial of degree below $d$, then this product vanishes
everywhere. Indeed a strict witness forces $v$ to take both signs by
the zeroth integral. The polynomial therefore has a root $q_0=e^{-t_0}$
on the ray. Divide out $q-q_0$ and multiply $v$ by
$\log t_0-\log t$. The new test keeps the strict witness and loses
one degree and one moment. This proves the result without having to
classify even roots.

In the same file, `mellin_moment` proves absolute integrability
and the formula for every complex derivative in an open Mellin strip.
The induction shrinks the two outer bounds at each step, leaving the
centre in the interior. [Real projection](../../TDCSG/Continuation/RealJetTransform.lean)
commutes with these integrals at real centres because the powers
$t^{\sigma-1}$ are real. Thus a positive scalar weight times a complex
polynomial of degree below $d$ is detected by $d$ moments.

For a common period define $P(q)=\sum_{i=0}^{N-1}(a_{i+1}-b_{i+1})q^i$.
Then $f=qP(q)/(1-q^N)$. The [kernel bounds](../../TDCSG/Continuation/RealJetKernel.lean)
use $q/(1-q^N)\le1/t$ and the extra factor $1-q$ when $P(1)=0$.
The [periodic comparison](../../TDCSG/Continuation/RealJetPeriodic.lean)
identifies the transform with the actual analytic continuation using
the ordinary series. Equality of analytic germs transfers every finite
jet. The existing path theorem still requires avoiding one at *every*
time if continuing an entry of nonzero mean.

| Assumptions at a single real centre | Readings | Checked theorem |
| --- | ---: | --- |
| $\sigma>1$ | $N$ | `above_one` |
| $\sigma>0$, $\sigma\ne1$ | $2N-1$ | `positive` |
| $\sigma=1$, starting with the residue | $N$ | `at_one` |
| Equal means, $\sigma>0$ | $N-1$ | `centered`, `fixed_mean` |
| Equal means and $a_0=b_0$, $\sigma>0$ | $\max(N-2,0)$ | `centered`, `degree_last`, `fixed_last` |

In the last two rows at one take the regular coefficients after
the matched residue. [Pole cancellation](../../TDCSG/Continuation/RealJetPole.lean)
uses the entire continuation of the difference table. The analytic
order of its product with $s-1$ increases by exactly one, with infinite
order allowed. This is why the residue plus $N-1$ regular coefficients
suffice for unrestricted data. With fixed last coefficient the degree
of $P$ drops before cancellation. The two affine counts are sharp by
dimension, including the zero-dimensional cases.

For [unknown means](../../TDCSG/Continuation/RealJetStrip.lean) the
checked strip proof replaces $f(t)$ by $f(t)-2f(2t)$. Its new numerator
after extracting $q$ is
$$
 (1+q^N)P(q)-2qP(q^2).
$$
Its degree is at most $2N-1$, it vanishes at one, and its lowest
nonzero coefficient is unchanged. Its Mellin transform above one is
$\Gamma(s)(1-2^{1-s})F(s)$. Multiply both sides by $s-1$ and continue
the identity to $\Re s>0$. Division by $s-1$ is needed only away
from one. Cancelling the polynomial root at one saves a reading.
The larger count compared to the sharp theorem is the cost of this
particular polynomial estimate.

## Beyond the positive axis, written bound

For any nonnegative integer $k$ put $A(q)=\sum_{n\ge1}(a_n-b_n)q^n$,
$B(q)=A(q)-2A(q^2)$ and $G(t)=B(e^{-t})$. The denominator of $A$
divides the least common multiple of $1-q^N,1-q^M$, of degree $D$.
Its roots are simple. For $B$ use the same denominator evaluated
at $q^2$ and cancel the root at one, giving degree $E=2D-1$.
Indeed $A$ has at most a simple pole there with identical principal
part to $2A(q^2)$. With matched means use $B=A$, $E=D-1$ and omit
the dyadic factor below. If $E=0$ here the difference vanishes.

The rational function $B$ is bounded at infinity, analytic at zero
and vanishes there. The operator $(q\,d/dq)^k$ raises the denominator
power to at most $k+1$. For $k>0$ it kills the limiting constant at
infinity, giving numerator degree at most $(k+1)E-1$. For $k=0$
use $E$. The lowest term retains a nonzero coefficient, multiplied
by its positive index to power $k$. All derivatives of $G$ stay
bounded near zero and decay exponentially at infinity. Hence on
$\Re s>-k$,
$$
 \int_0^\infty t^{s+k-1}(-1)^kG^{(k)}(t)\,dt
 =\Gamma(s+k)(1-2^{1-s})F(s).
$$
First integrate the exponential series for $\Re s>1$. Absolute
integrability follows from cancellation of $n^k$ against the added
power in the integral, leaving a bounded coefficient times
$n^{-\Re s}$. Analytic continuation proves the asserted identity
with removable values filled in. The denominator stays positive
on $(0,1)$ after choosing its sign. The numerator has a root at zero,
so the preceding degree bounds give sufficient reading counts on
the corresponding real interval by the sign argument. At one
use $R_a-R_b$ for arbitrary means, since the dyadic factor has a
simple zero with derivative $\log 2$. For matched means read the
entire difference directly. Sharpness at nonpositive points is open
here. This argument does not assign signs to complex Mellin weights.

## Reading one anonymous stride entry

This deduction uses the [stride model](holonomy-stable-stride.md)
on the actual unit basis. A monoid representation $B$ of residues
extends $T_u v(x)=v(xu)$ for every unit $u$. With $m=\varphi(N)$
and $w=y/x$, its entry sequence is
$$
 a_j=B_j(x,y)=m^{-1}\sum_\chi b_\chi(j)\overline{\chi(w)}.
$$
The multipliers are zero or roots of unity by finiteness of the
monoid. A value one forces every summand to equal one by real parts,
hence $B_j=T_w$. Thus any unit fixing $j$ under multiplication is
one by cancellation. If $p\mid(j,N)$ and $p^e\parallel N$ with
$e>1$, a nonidentity stabilizer is $1+p^{e-1}$ on that component.
For $e=1$ and odd $p$, use $-1$. Extend by one elsewhere.

The only extra possibility is $N=2M$ with $M$ odd, $j$ even and
coprime to $M$. Then $j$ is a unit times $1+M$ modulo $N$.
The invertible idempotent $B_{1+M}$ is identity, so the entire law
factors through $M$. The two unit groups identify, including $M=1$.
Conversely lifting a law through this quotient preserves its entry
sequence. After descent the locations of the ones form exactly one
residue class. Their spacing gives the period, their class gives $w$.
Simultaneous translation of $x,y$ remains invisible. The full matrix
is now known since $B_j(r,s)=a_{(wr/s)j}$ for units $r,s$.
The character basis then recovers each $b_\chi$, hence the associated
Dirichlet series with the [selected Euler factors](holonomy-stride-mellin.md).
At an unknown but bounded level the theorem determines the sequence
by comparing all possible periods. Odd doubling cannot be detected
even by the whole germ.

At fixed level, stochastic laws fix constants. Both their average
and $B_0$ are invariant under multiplication by any unit on either
side, and so are the uniform averaging matrix. Thus the mean and
the last coefficient of any entry are both $1/m$. The same holds
whenever the principal multiplier is identically one. With known
ratio the unit positions also agree. If only $h$ positions can differ,
a nonzero real component of $P$ has at most $h-1$ positive roots
by Descartes' rule. A matched mean consumes one at $q=1$, so at most
$\max(h-1,0)$ readings suffice. For example with $N>1$ and a known
stochastic ratio take $h=N-\varphi(N)-1$.

**Parity.** For two nonprincipal Dirichlet characters of one modulus
$N>2$ with the same parity $\epsilon$, the mean difference is zero,
and the differences vanish at nonunits and $\pm1$. In the original
positive powers let $U(q)$ be a nonzero real component of $qP(q)$
with $h$ nonzero terms. The indices pair up and
$q^NU(1/q)=\epsilon U(q)$. Exterior and interior positive roots
pair with multiplicity. For odd characters the root at one consumes
at least one of the $h-1$ possible roots, giving $h/2$ sufficient
readings. For even characters it consumes at least two by differentiating
the identity, giving $h/2-1$ sufficient readings. For $h=2$ a nonzero
even centered difference is impossible. Use $h\le\varphi(N)-2$,
or the actual size of the union of the component supports.
These are upper bounds on discrimination within a finite family.

## Sixfold control

On the two character lines at level six use the following multipliers.
Write $p_d(j)$ for the indicator of coprimality with $d$, and $\chi_3$
for the nonprincipal character modulo three. The choices are
$(p_3,p_2\chi_3)$ and $(p_2,\chi_3)$. These pairs are multiplicative
on residues and agree on units. At ratio five the entry is half the
principal multiplier minus half the sign multiplier. The two blocks
in positive order are
$$
 (0,1/2,0,1/2,1,0),\qquad (0,1/2,1/2,-1/2,1,0).
$$
Both give $4/21$ in the ordinary generating variable $q=1/2$.
They are mixtures, with half coefficients and a possible negative
entry. The [single-character separation theorem](holonomy-rational-row.md)
remains intact. For the second entry minus the first,
$$
 f(t)=\frac{e^{-3t}(1-2e^{-t})}{2(1-e^{-6t})}.
$$
It changes sign once at $\log 2$. The [formal example](../../TDCSG/Continuation/RealJet.lean)
checks the exact binary collision and proves that at any real
Dirichlet collision above one the derivatives differ. The general
theorem `simple` applies when the difference numerator is a positive
multiple of $c-q$ on the open unit interval, also below one for
matched means.

**Existence and uniqueness, written.** The one-switch argument gives
at most one zero counting multiplicity on $(1,\infty)$. At two every
pair $\tfrac12(6n+3)^{-2}-(6n+4)^{-2}$ is negative since $(4/3)^2<2$.
At three, $1/54$ alone exceeds the entire negative sum, bounded by
$1/64+1/1000+\int_1^\infty(6x+4)^{-3}dx=1/64+1/1000+1/1200$.
The intermediate value theorem gives the unique crossing.

## Checks, context and next tests

Run from the repository root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.RealJet
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/RealJet.lean
```

The [script](../../scripts/continuation/RealJet.lean) checks all 36 products per law,
the binary digits and public examples. Its direct 4096-block bisection
gives $\sigma\approx2.604654$. Independent logarithmic quadrature at
this approximation gives Mellin residual about $-6.7\cdot10^{-9}$
and derivative about $0.015138$. These floating estimates have no
certified error bars. Exact integer evaluation of the weighted
falling factorials checks 4986 positive sums, for
$1\le M\le N\le12$, $1\le k\le D$, $r=1/10,1/2,9/10$ and
$x=101/100,2$. The printed theorem dependencies use propositional
extensionality, classical choice and quotient soundness only.

For context see the [Hurwitz zeta integrals](https://dlmf.nist.gov/25.11)
and [Dirichlet character sums](https://dlmf.nist.gov/25.15).
The switch argument parallels Bhaskar and Song's
[Theorem 4 for the Laplace transform](https://arxiv.org/abs/1309.5056).
Their result concerns a one-sided integral. The proof here works
directly on the Mellin interval. [Nakamura](https://arxiv.org/abs/2008.02570)
studies special periodic combinations tied to functional equations
and real zeros. No priority claim is made for the bounds here.

A direct dyadic degree count loses sharpness. Requiring positivity
of the low-index portion of each weight derivative alone also fails.
For $(N,M,k)=(9,6,10)$, starting at the high end of the first ten
intervals, the alternating weighted reciprocal binomial sum is
$-1/12$. The positive interval at index $k$ is essential to that
estimate. Exact injectivity leaves conditioning open. Next test the
smallest singular values for distributed points versus one repeated
point, prove the weight lemma in Lean, and seek a sharp extension
to nonpositive real centres. A complex centre requires a separate
argument because the integral now has an oscillating factor.
