# Marked disk returns as first exits

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At the quarter cut with four winding bins the first two centered
return counts are $6$ and $148$.
Twice these numbers are the mean and second moment of the number of
fair steps from $2$ to the first visit to $0$ or $8$. This holds in every
size, with an invertible triangular rule at higher orders. Refining the
bins replaces each step by an independent midpoint exit time.

In the scaling limit four choices of the starting law give completed
quadratic $L$-functions. The functional equations follow from a finite
sine table and a Gaussian integral. A fifth positive law has the same
reciprocity and fails even coprime multiplicativity. There is also a
finite information test. Two thresholds preserve the same overlap of
exit laws but require different amounts of memory for coherent recovery.

![First-hit paths, centered counts and reciprocal laws](../figures/physics/14-exit-walk.svg)

**Scope.** Sections 1–2 give Lean results on the marked inverse, paths,
normalization, moment transform and composition of generating functions.
The physical lift and inverse use the linked earlier modules. The
probabilistic interpretation of composition and §§3–7 are written
arguments. The [integer and rational experiment](../../scripts/continuation/ExitWalk.lean)
checks finite examples. See the [independent review](referee-report-exit-walk.md).

## 1. Two exact descriptions of one scalar

Take the [tangent logistic model](smoothing-tangent.md) with centers
zero and one, radius $1/2$, order $q>0$, $M\ge1$ bins, block length
$q(M+2)$ and squared-radius width $0<h\le1/(4096(M+2)^3)$.
The half-step turns about zero and exchanges centers by $z\mapsto1-z$.
Two half-steps give one physical word. In the boxes
$|(M+2)x_h-i|\le1/4$ of the activation $x_h$, retain both source sides
on $i+j<M+1$, only the upper on equality and neither otherwise.
The test includes the closing edge. At odd steps upper means physically
lower. A closed decorated record of length $2p>0$ has a
[unique marked physical lift](../../TDCSG/Smoothing/TangentRecords.lean),
including repetitions of shorter periods.

For $1\le i,j\le M$, $0\le a\le M$, write
$$
 A_{ij}=2[i+j<M+1]+[i+j=M+1],\qquad b_i=[i\le a]-a/M,\qquad
 \Delta_{2p}=\sum_i b_i(A^{2p})_{ii}.
$$
This is the actual sum of weights on
[decorated records](../../TDCSG/Physics/DyadicReturn.lean).
The empty paths give $\Delta_0=0$. Put $N=2M$ and let $T$ be the
number of steps of a simple symmetric walk from $2a$ to its first visit
to $0$ or $N$. An endpoint start gives $T=0$. For $w\ge0$ put
$$
 y=-\left(\frac{w-1}{w+1}\right)^2,\qquad
 z=\frac{1+y}{1-y}=\frac{2w}{1+w^2}.
$$
Then
$$
 \boxed{1+4\sum_i b_i[(I-yA^2)^{-1}]_{ii}
     =\frac{w^{2a}+w^{2M-2a}}{1+w^{2M}}=\mathbb E z^T.} \tag{1}
$$
The [Green identity](holonomy-return-resolvent.md) gives the first
equality. Only near $y=0$ do we use the geometric expansion
$1+4\sum_{p\ge1}\Delta_{2p}y^p$. The deterministic disk model
supplies a scalar observable. The paths on the right have their own
sample space. Equation (1) does not produce random steps of a disk orbit.

**Convergence with an explicit error.** In
[ExitWalk](../../TDCSG/Continuation/ExitWalk.lean), `firstHit` checks a
word in $\{0,1\}^t$ chronologically. Every site before a step must be
interior and the final site must be a barrier. Let $p_j(t)$ be the number
of accepted words from $j$ divided by $2^t$. Splitting off the first bit
averages the two neighboring masses at time $t-1$. If $f_0=f_N=1$ and
$f_j=z(f_{j-1}+f_{j+1})/2$ inside, put
$$
 H_j=1+j(N-j),\qquad \rho=1-1/(1+N^2).
$$
The neighbor average of $H$ is $H_j-1\le\rho H_j$.
For $z\ge0$ and $C\ge\max_j|f_j|$, induction on $m$ gives
$$
 \left|\sum_{t<m}p_j(t)z^t-f_j\right|
 \le C H_j(z\rho)^m. \tag{2}
$$
Indeed after one step the endpoint error vanishes and the interior
error follows the same recurrence. Thus $z\rho<1$ suffices, extending
strictly above one. At $z=1$ the constant solution proves normalization.
For (1) the solution is $(w^j+w^{N-j})/(1+w^N)$ by direct substitution.
These are `Solution.remainder`, `hasSum_mass` and `hasSum_reading` in
`TDCSG.Continuation.ExitWalk`. The bounds include $w=0,1$.

## 2. Moments and refinement

For each $p\ge1$, [`hasSum_moments`](../../TDCSG/Continuation/ExitWalkMoments.lean)
proves convergence of the path sum giving
$$
 4\Delta_{2p}=\mathbb E\left[\sum_{k=1}^p
       2^k\binom{p-1}{k-1}\binom{T}{k}\right]. \tag{3}
$$
To see why coefficient comparison works, take small **positive** $y$.
On the arc $w=(1+i\sqrt y)/(1-i\sqrt y)$ the parameter is $y$, and
$z=(1+y)/(1-y)$ still satisfies (2). Take the real part of the complex
solution. For each $t$, expand $(1+2y/(1-y))^t$ by the binomial formula
and expand each $(1-y)^{-k}$. All terms are nonnegative, so the double
series can be summed in either order. Its finite total proves separate
integrability of every binomial moment. Compare to the
[marked germ](../../TDCSG/Continuation/ReturnResolventSeries.lean).
For the difference, absolute convergence at one positive argument
bounds the tail after the constant by $O(y)$ as $y\downarrow0$.
Remove the constant, divide by $y$ and repeat. The diagonal $2^p$ in
(3) recovers all the binomial moments in turn. In particular
$$
 \mathbb E T=2\Delta_2,\qquad \mathbb E T^2=2\Delta_4 .
$$
[Examples](../../TDCSG/Continuation/ExitWalkExamples.lean) check the
four-bin counts by integer matrix powers, the two moments $12$ and $296$,
the value $68/257$ at $z=4/5$ and a threefold refinement.

Write $G_{N,j}(z)=\sum_t p_j(t)z^t$. For integer $l\ge1$,
[`hasSum_refinement`](../../TDCSG/Continuation/ExitWalkRefinement.lean)
gives
$$
 G_{lN,lj}(z)=G_{N,j}\big(G_{2l,l}(z)\big),\qquad
 G_{2l,l}(z)=\frac{2w^l}{1+w^{2l}} . \tag{4}
$$
This substitutes $w^l$ for $w$. The formulas cover $0\le z\le1$.
Conditioning on a coarse walk time shows that the refined time has the
law of a sum of that many independent copies of the midpoint time,
independent of the coarse time. Uniqueness follows by coefficient
comparison at zero. In particular the
[dyadic substitution](physics-dyadic-return.md) has a random clock
interpretation for this scalar. A physical disk half-step retains its
original duration.

## 3. The scaling limit, including Mellin moments

For $0<a<M$, let $T_l$ start at $2la$ between $0$ and $lN$.
Put $U_l=T_l/l^2$. Write $R_a(x)=\cosh((M-2a)x)/\cosh(Mx)$.
Equation (1) at $w=e^{-x}$ gives $\mathbb E(\operatorname{sech}x)^T=R_a(x)$.
For $x\ge0$ this implies
$$
 \mathbb E e^{-x^2U_l/2}=R_a\left(l\operatorname{arcosh}
     e^{x^2/(2l^2)}\right)\longrightarrow R_a(x).
$$
The argument is $x+x^3/(12l^2)+O_x(l^{-4})$ by the Taylor expansion
of $\log\cosh$. Let $\tau$ be the first exit of Brownian motion from
$(0,N)$ started at $2a$, with variance $t$ at time $t$.
The process $e^{-x^2t/2}\cosh((M-B_t)x)$ is a martingale by independent
Gaussian increments. Stop at $t\wedge\tau$. Its stopped values are
bounded by $\cosh(Mx)$ and $\tau$ is finite almost surely, since each
unit interval gives a fixed positive chance of displacement bigger
than $N$. Taking expectations and then $t\to\infty$ gives the same
transform $R_a(x)$. Convergence of all ordinary moments of
$e^{-U_l}$ to those of $e^{-\tau}$ implies weak convergence on $[0,1]$
by polynomial approximation. The limit has no mass at zero, hence
$U_l\Rightarrow\tau$.

The convergence extends to **all complex moments, locally uniformly**.
For any initial site the mean time in $[0,lN]$ is $j(lN-j)$, by the
first-step recurrence with zero endpoint values and source one.
Finiteness follows from (2), and a function with zero boundary and
vanishing second differences is zero. Markov's inequality on blocks
of $l^2N^2$ steps therefore gives
$\Pr(U_l>kN^2)\le4^{-k}$. At the other end
$\cosh v\le e^{v^2/2}$ by comparing series, so the transformed argument
is at least $x$. Since $R_a(v)\le2e^{-2v}$ for $v\ge0$,
$$
 \Pr(U_l\le t)\le2e^{x^2t/2-2x}=2e^{-2/t}\quad(x=2/t).
$$
The same early bound holds for $\tau$, with a geometric late bound
from independent increments. These bounds survive any mixture of
interior cuts. They uniformly control both tails of $u^s$ and its
$s$-derivatives on compact sets of exponents. On a compact subinterval
of $u>0$ use weak convergence with continuous cutoffs and a finite net
in $s$. Removing the cutoffs proves the assertion and entireness.
Endpoint starts would invalidate the negative moments.

## 4. Four completions from one table

Choose the cut once, uniformly in the indicated set. For $x>0$ expand
$1/(1+e^{-2Mx})$ in (1). Then
$$
 \mathbb E_a R_a(x)=d\sum_{n\ge1}c(n)e^{-2nx}.
$$
Each table has period $N=2M$, vanishes on even indices and changes
sign on translation by $M$. The lower half entries are one on units
and zero otherwise. At the midpoint the two numerator monomials
coincide, explaining the factor two.

| $M$ | $N$ | Cuts | $d$ | $c$ | $\mathbb E_a\sin(\pi a/M)$ |
| ---: | ---: | :--- | ---: | :--- | :--- |
| 2 | 4 | 1 | 2 | $\chi_{-4}$ | $1$ |
| 4 | 8 | 1 | 1 | $\chi_{-8}$ | $\sqrt2/2$ |
| 10 | 20 | 1, 3 | $1/2$ | $\chi_{-20}$ | $\sqrt5/4$ |
| 12 | 24 | 1, 5 | $1/2$ | $\chi_{-24}$ | $\sqrt6/4$ |

The [positive clock classification](physics-return-clock.md) identifies
these primitive characters. The additional size $M=6$ removes multiples
of three from $\chi_{-4}$, giving $(1+3^{-s})L(s,\chi_{-4})$.
Its imprimitive table does not enter the four reciprocity statements.

Put $X=\pi\tau/(2N)$ and
$\Lambda_c(s)=(N/\pi)^{(s+1)/2}\Gamma((s+1)/2)\sum_{n\ge1}c(n)n^{-s}$.
For $\Re s>1$ multiply the transform by $x^{s-1}$ and integrate.
Absolute convergence follows from $\sum n^{-\Re s}<\infty$ and §3.
The gamma integral and duplication formula give
$$
 2^{s/2-1}\Gamma(s/2)\mathbb E\tau^{-s/2}
   =d\,2^{-s}\Gamma(s)\sum_{n\ge1}c(n)n^{-s},
 \qquad
 \boxed{\mathbb E X^{-s/2}=\frac{d}{\sqrt N}\Lambda_c(s).} \tag{5}
$$
The left side supplies an entire continuation of the completed
function, also the locally uniform limit of the analogously scaled
walk moments. This identifies the same germ on the absolute half-plane
as [periodic continuation](holonomy-periodic-series.md) after completion.

## 5. Reciprocity without a Dirichlet functional equation

The finite fact needed beyond the series expansion is
$$
 \mathbb E_a\sin(2\pi na/N)=\frac{d\sqrt N}{4}c(n)
 \quad(n\text{ odd}). \tag{6}
$$
Reflection $n\mapsto M-n$ preserves both sides and translation by
$M$ negates them. At ten bins the average is
$\sin(\pi n/5)\cos(\pi n/10)$, equal to $\sqrt5/4$ at $1,3$
and zero at $5$ by the pentagon identities. At twelve bins it is
$\sin(\pi n/4)\cos(\pi n/6)$, equal to $\sqrt6/4$ at $1,5$
and zero at $3$. The first two rows follow immediately.
The script independently checks the identities in cyclotomic rings.

Define $\phi(u)=\mathbb E e^{-\pi Xu^2}=\mathbb E_a R_a(\pi u/\sqrt N)$.
For $u\ne0$ its series is $d\sum c(n)e^{-2\pi n|u|/\sqrt N}$.
Partial sums of $c$ are bounded by periodicity and mean zero. Summation
by parts bounds every partial series by a common constant times
$e^{-2\pi |u|/\sqrt N}$. Thus, with phase $e^{-2\pi i u\xi}$,
$$
 \widehat\phi(\xi)=\frac{d\sqrt N}{\pi}
      \sum_{n\ge1}\frac{n c(n)}{n^2+N\xi^2}. \tag{7}
$$
To identify this series, set $F(r)=\cosh((M-r)v)/\cosh(Mv)$ on
$[0,N]$. Integrating $F''=v^2F$ twice against $\sin(n\pi r/N)$
uses $F(0)=F(N)=1$ and gives the sine coefficient
$4n\pi/(n^2\pi^2+N^2v^2)$ for odd $n$, zero for even $n$.
The odd periodic extension is piecewise smooth, so its sine series
converges at each interior $r$. Take $r=2a$, $v=\pi\xi/\sqrt N$,
average and use (6). This is precisely (7), proving $\widehat\phi=\phi$.

Tonelli at frequency zero gives $\mathbb E X^{-1/2}=\int\phi=1$.
Fubini and the Gaussian Fourier transform now give
$\phi(\xi)=\mathbb E[X^{-1/2}e^{-\pi\xi^2/X}]$.
Taking $\xi^2$ through the nonnegative integers identifies all moments
of the two pushforwards by $x\mapsto e^{-\pi x}$. Polynomial density
on $[0,1]$ identifies the measures. Thus for bounded measurable $g$,
$$
 \mathbb E g(X)=\mathbb E[X^{-1/2}g(1/X)]. \tag{8}
$$
By truncation and §3 this also applies to $g(x)=x^{-s/2}$, giving
$\Lambda_c(s)=\Lambda_c(1-s)$. Under weighting by $X^{-1/4}$ and
normalization, $\log X$ is symmetric. Its characteristic function at
$t/2$ is $\Lambda_c(1/2+it)/\Lambda_c(1/2)$.

### A positive reciprocal control

For $M=8$ put $u=\sin(\pi/8)$, $v=\sin(3\pi/8)$,
$\beta=(1-u)/v$ and $d=1/(1+\beta)$. Choose $a=1,3$ with
probabilities $d,d\beta$. The odd entries of the lower half are
$1,\beta,\beta,1$. The identities $u+\beta v=1$ and
$v-\beta u=\beta$ prove (6) by the same symmetries.
All of (5)–(8) hold. Yet $c(3)c(5)=\beta^2\ne-1=c(15)$.
The [separate zero certificate](holonomy-exit-zero.md) and its
[review](referee-report-exit-zero.md) concern this combination alone.
Positivity and the Fourier calculation here give no zero location
for the four individual characters.

## 6. Which clocks split into independent sums?

A law on the real line is infinitely divisible under addition if for
every integer $m\ge1$ it is a sum in law of $m$ independent identically
distributed variables. Each **single cut**, the two equal mixtures
in §4 and the control in §5 have this property on the original grid,
on every integer refinement and in the Brownian limit.

Here is a finite proof. Let $s=z^2$ and $C_j$ be the Chebyshev polynomial
with $C_j(\cosh x)=\cosh(jx)$. Up to a positive constant,
$$
 C_j(1/z)=z^{-j}\prod_{0<k<j,\ k\ \mathrm{odd}}
                (1-s\cos^2(k\pi/(2j))).
$$
This follows by pairing the roots given by the cosine formula. For one
cut the quotient is $C_{|M-2a|}/C_M$ at $1/z$. Pair the $k$th odd
numerator frequency with the same odd index in the denominator.
Its squared cosine is smaller or equal. For the two mixtures the
numerators before division are $C_6 C_2$ at ten and $C_6 C_4$ at
twelve. Cancel the shorter factor and list the remaining denominator
angles in units of $\pi/(2M)$.

| $M$ | Denominator | Numerator |
| ---: | :--- | :--- |
| 10 | $1,3,7,9$ | $5/3,5,25/3$ |
| 12 | $1,5,7,11$ | $2,6,10$ |
| 8 | $1,3,5,7$ | $A,4,8-A$ |

In the last row use
$\cosh(6x)+\beta\cosh(2x)=\cosh(2x)(2\cosh(4x)-1+\beta)$.
Here $A=4\arccos((1-\beta)/2)/\pi\in(4/3,2)$.
In every row the numerator angles dominate the corresponding
denominator angles in order. Supply missing numerator factors with
squared cosine zero. After the minimum number of steps is removed,
normalize at one. Each paired quotient contributes
$$
 \exp\left(\sum_{r\ge1}\frac{b^r-a^r}{r}(s^r-1)\right),
 \qquad 0\le a\le b<1 .
$$
This is a sum of independent Poisson jumps of sizes $2r$, with
summable mean counts $(b^r-a^r)/r$. Divide those means and the
deterministic shift by $m$ to obtain an $m$th convolution root.

The same single-cut polynomial proof works for the midpoint time of
any interval $[0,2l]$, including odd $l$, since its numerator is one.
By (4) the deterministic number of coarse steps thus gives a sum of
divisible times. Each Poisson jump of size $2r$ becomes a sum of
$2r$ independent midpoint times, still a valid jump distribution.
This proves divisibility on all refined grids. For the limit, take
nonnegative $m$th roots in law of $U_l$. They are tight because each
summand is bounded by the sum in the construction. A subsequential
limit has Laplace transform $(\mathbb E e^{-z\tau})^{1/m}$ by §3,
hence its $m$-fold convolution is the required law.

Positivity of cut weights alone is insufficient. At eight bins with
weights $1:63$ on $1,3$ the fourth log coefficient of the generating
function of $(T-2)/2$ is $-511/128$. See the
[exact eight-bin threshold](referee-report-exit-walk.md#the-exact-eight-bin-threshold)
for necessity and sufficiency. Even the ratio $1:12$ fails on this
grid, yet [every finer integer grid and the limit](holonomy-exit-refinement.md)
are infinitely divisible. All these assertions concern addition of
times. Taking the logarithm of a time changes the problem.

## 7. What a time threshold preserves

Here is a different use of the two steps per observation. Order the
distinct interior starting distances as $i=1,\ldots,\lfloor M/2\rfloor$,
representing folded sites $2i$. Write $F_r(i)=\Pr_{2i}(T=2r)$.
A single threshold of $T$ preserves the exact overlap
$\sum_r\min(F_r(i),F_r(j))$ of **any chosen pair** of these laws.
Different optimal thresholds can have different quantum recovery costs.

**Single crossing.** On surviving sites the folded two-step matrix $K$
has entries $1/4,1/2,1/4$ about the diagonal, dropping the absorbed
left transition at the first row. The final row has subdiagonal $1/2$
and diagonal $1/2$ at even $M$, or $1/4,3/4$ at odd $M$.
For just one site take the corresponding diagonal and assign the
remaining probability to absorption. The vector $g=F_1$ is supported
on the first site and $F_r=K^{r-1}g$, since odd times cannot hit.
All two-row, two-column minors of $K$ are nonnegative. A nonzero
negative product in the determinant can occur only for the same two
adjacent rows and columns, where the diagonals dominate it. For
$r<s$, the matrix with columns $g,K^{s-r}g$ also has nonnegative
ordered minors. Multiplying on the left by $K^{r-1}$ preserves this
property by the two-row determinant expansion. Thus for $i<j$,
$$
 F_r(i)F_s(j)\ge F_r(j)F_s(i).
$$
Once $F_r(i)<F_r(j)$ there can be no later strict reverse inequality.
The first site of the pair has strictly earlier possible hits and the
total masses agree. Therefore the pointwise minima use the same row
through the early part and the other through the late part. Grouping
times at the crossing preserves their sum. On a finite cutoff, group
the remaining tail as one last outcome. For a cutoff beyond the
crossing this preserves the same overlap exactly.

**One tied threshold costs an extra dimension.** Use a finite erased
outcome register. For each of two logical letters take its diagonal
erased state $\rho_i$ from the probabilities of the groups. A visible
copy of the group and an orthogonal letter label with square-root
amplitudes realize the required Gram blocks. By the
[flag criterion](physics-flag-budget.md), with enough space the optimal
success is $\max\operatorname{tr}S$ over $0\le S\le\rho_i$ for both
letters. This equals the sum of pointwise minima. They bound each
diagonal and the diagonal choice works. At equality every diagonal
saturates some constraint. The corresponding row of $\rho_i-S$ must
vanish by positivity, so the maximizing $S$ is unique.

At $M=4$, cuts $1,2$ have probabilities $1/4,0$ at time two,
$1/8,1/8$ at four and $3/32,1/8$ at six. Thus both tests in the
table attain the overlap $3/4$. Use the full visible dimension four
and two logical outputs. In each case the maximizing residuals have
rank one each, so one failure dimension suffices.

| Early group | Early probabilities | Optimal success diagonal | Success dimensions |
| :--- | :--- | :--- | ---: |
| $T\le2$ | $1/4,0$ | $0,3/4$ | 1 |
| $T\le4$ | $3/8,1/8$ | $1/8,5/8$ | 2 |

With total ancilla dimension two the second test attains precisely
$19/32$. Positive success forces one success and one failure dimension,
since the two records differ. Write $S=vv^*$ and $x,y$ for the squared
moduli of its two coordinates. Both full-rank states lose at most one
rank, and the sum of residual ranks must be at most two. Both residual
determinants therefore vanish, giving
$8x/3+8y/5=8x+8y/7=1$. This forces $(x,y)=(3,35)/64$.
Taking real square roots produces positive semidefinite residuals
with zero determinant and nonnegative diagonals. The flag criterion
gives attainability with coherence on the logical off-diagonal.
The first test still attains $3/4$. These are codes built from the
exit probabilities, without any assumption of quantum disk dynamics.

### Other observations and limits

* The complete time law forgets the orientation $a\leftrightarrow M-a$.
  For known $M$ a mixture on folded sites can nevertheless be recovered
  from the first $\lfloor M/2\rfloor$ even hit probabilities. The
  matrix is triangular since $F_r(i)=0$ for $r<i$ and $F_i(i)>0$.
  The latter is $4^{-i}$, doubled at the midpoint. This exponentially
  small diagonal warns against transferring an error bound from
  [two raw gated lists](physics-gate-recovery.md), where changing the
  second mark can detect a general radial profile. The
  [signed multiset theorem](physics-spin-multiset.md) permits changes
  of individual saturation edges. Its cancellations do not leave the
  unmodified nonnegative walk recurrence available.
* A threshold is a nested time cut. The
  [laminar tensor bound](tensor-laminar-field.md) requires a shared
  index tensor on a family of nested or disjoint cuts. Here the matrix
  entries are probabilities and the proof uses the order of minors.
  In fact the folded mass matrix is invertible over the reals but the
  integer path counts obtained by multiplying column $r$ by $4^r$
  lose rank modulo two for even $M$, by the midpoint diagonal.
  A useful next test is the optimal grouping with three letters
  and a common finite flag budget. The pairwise crossing argument
  gives candidate breakpoints, leaving the simultaneous rank
  constraints to check.
* Diagonal erased states retain no complex loop products. The
  [selector test](physics-cyclic-selector.md) requires coherent
  labels and their adjoint action. Even a full scalar exit law cannot
  distinguish two preparations having the same diagonal probabilities
  and different phases. One can change the phase of a component
  before copying its group to the visible register without changing
  the erased state.
* Both the [fivefold photograph test](walls-golden-pair.md) and the
  [fixed-lens test](critical-fixed-lens.md) concern hard closed-disk
  words. The former counts all distinct endpoints and tests a
  two-way match. The latter uses three blocks to detect strict
  descent from a rim. Our selection discards sides, keeps marked
  multiplicities and varies the smoothing width with $M$. Neither
  an exclusion of a spatial pattern by these counts nor an inference
  of a hard critical radius follows. A separate comparison would need
  a map preserving the actual sites and the closed rim tests.

## Context and reproduction

The absorbing recurrence and mean are classical, for example
[Aldous and Fill, §5.1](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch5.S1.html).
[Biane, Pitman and Yor, §§3–4 and 6.1](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/biane-pitman-yor.pdf#page=25)
give the general starting-point Brownian quotient in (6.1), Mellin
methods and the issue of positivity for general characters.
[Pitman and Yor](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/infinitely-divisible-laws-associated-with-hyperbolic-functions/D91B384C84FA02C55A332B396BB85385) study the
midpoint hyperbolic law and the conductor-four interpretation.
The Gaussian mixture reciprocity principle appears in
[Barndorff-Nielsen, Kent and Sørensen, §2](https://sccn.ucsd.edu/~jason/nvmm.pdf#page=4).
We make no priority claim for the individual laws. The connection
here starts at the actual marked return and specifies the clock,
cut weights and information lost along the way.

From the project root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Continuation.ExitWalkExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean \
  --run scripts/continuation/ExitWalk.lean --check
```

The script computes integer matrix powers and solves the discrete
Poisson equations for six binomial moments through $M=16$. It also
checks first-hit remainders at three step weights, refinements by
$2,3,4$, the finite sine identities, the logarithmic polynomials in
the review, ordered minors through step forty and the two threshold
ties. It compares the generated SVG byte for byte. Omit `--check`
to write the plate. The plots show exact counts with rounded dot
sizes. Finite checks alone establish none of the limiting arguments.
