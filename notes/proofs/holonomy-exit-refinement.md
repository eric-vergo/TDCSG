# Integer refinement can create infinite divisibility

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For a positive integer $l$ start the symmetric walk in $[0,16l]$
at $2l$ or $6l$ with probabilities $1/13$ and $12/13$. Let $T_l$
count steps to the first endpoint. **The law of $T_l$ is infinitely
divisible under addition on the real line exactly when $l\ge2$.**
The Brownian limit of $T_l/l^2$ is infinitely divisible too.
The weights stay fixed throughout. This is a written proof using
the [marked exit law](holonomy-exit-walk.md) and the Lean
[composition identity](../../TDCSG/Continuation/ExitWalkRefinement.lean).
It concerns neither logarithms of times nor the distinct reciprocal
weights used in the [zero example](holonomy-exit-zero.md).

## The one negative term

For $V=(T_1-2)/2$ write $G(y)=\mathbb E y^V/\Pr(V=0)$,
$D_j=j[y^j]\log G$. The [eight-bin calculation](referee-report-exit-walk.md#the-exact-eight-bin-threshold)
gives $D_j=\sum_{k=1,3,5,7}\cos^{2j}(k\pi/16)-2^{-j}-S_j$,
where $S_0=2$, $S_1=1$, $S_j=S_{j-1}-(13/16)S_{j-2}$.
Through eleven, expand the cosine power to get
$4(\binom{2j}j-2\binom{2j}{j-8})/4^j$ for the sum, taking the
second binomial as zero for $j<8$. The resulting coefficients are
$$
\begin{aligned}
 (D_1,\ldots,D_6)&=\left(
 \frac12,\frac{15}8,\frac{41}{16},\frac{251}{128},
 \frac{183}{256},-\frac{219}{2048}\right),\\
 (D_7,\ldots,D_{11})&=\left(
 \frac{123}{4096},\frac{25847}{32768},\frac{91535}{65536},
 \frac{709765}{524288},\frac{824863}{1048576}\right).
\end{aligned}
$$
For $j\ge12$, $|S_j|\le2(\sqrt{13/16})^j<(24/25)^j$ by the
conjugate roots and the inequality at twelve. The first squared
cosine exceeds $24/25$ and the second exceeds $1/2$.
Only $D_6$ is negative, ruling out divisibility on the original grid.
Indeed an iid decomposition of $V$ must have nonnegative integer
summands by its positive mass at zero. Then the formal root
$G^{1/m}$ has nonnegative coefficients for every $m$, impossible
since $m(G^{1/m}-1)$ tends coefficientwise to $\log G$.

## All finer integer grids

Let $C_l$ denote the Chebyshev polynomial of the first kind.
With $y$ the square of the step variable put
$$
 P(y)=C_l(1/\sqrt y)^{-2}
   =c_l y^l\prod_{0<k<l,\ k\ \mathrm{odd}}
       (1-y\cos^2(k\pi/(2l)))^{-2}.
$$
This is the square of the midpoint clock transform, normalized
by $P(1)=1$. By composition the generating function of
$(T_l-2l)/2$ is proportional to $(P(y)/y^l)G(P(y))$.
All positive-degree log coefficients of the first factor are
nonnegative. For the second we must offset $D_6P^6/6$.
The series are absolutely summable at one, since $P$ has
nonnegative coefficients and all reciprocal roots in $G$ have
modulus below one. Once the combined log coefficients are
nonnegative they are the rates of independent Poisson jumps,
giving convolution roots by division of rates.

For $l\ge2$ write $\theta=\pi/(2l)$ and $a=\cos^2\theta$.
Extract the factor at the nearest pole,
$$
 P(t/a)=\frac{\beta\,\mathbb E t^X}{(1-t)^2},\qquad
 \beta=4\tan^2\theta/l^2,\qquad \mathbb E X=1+1/(2\sin^2\theta).
$$
The remaining product has nonnegative coefficients supported on
integers at least $l$ and finite sum at one. To check the constants
set $Y(t)=C_l(\sqrt{a/t})$. Series division gives
$\beta=Y'(1)^{-2}$ and the mean $-Y''(1)/Y'(1)$. Use
$C_l'(\cos\theta)=l/\sin\theta$ and
$(1-a)C_l''(\sqrt a)=\sqrt a\,C_l'(\sqrt a)$ from differentiating
the multiple-angle formula.

For iid copies with sum $Z_j=X_1+\cdots+X_j$, set
$$
 b_j=[t^n]P(t/a)^j=\beta^j\mathbb E
  \left[\mathbf1_{Z_j\le n}\binom{n-Z_j+2j-1}{2j-1}\right].
$$
We only need $b_6>0$, so $n\ge6l$. Rescaling the variable affects
all contributions in degree $n$ equally. Use $D_5,D_8>7/10$.

* For $l\ge3$, $\pi^2/l^4\le\beta\le12/l^4$ and
  $\mathbb E X\le1+2l^2/9$, by the bounds for $\tan\theta/\theta$
  and $\sin\theta/\theta$ up to $\pi/6$. When $n\le8l^2$,
  couple $Z_5\le Z_6$. The binomial ratio gives
  $b_6/b_5\le\beta(n-6l+11)^2/110\le768/110$.
  Thus $D_5 b_5/5>|D_6|b_6/6$.
* For $l\ge3$ and $n\ge8l^2$, Jensen's inequality applied to
  $\prod_{i=1}^{15}(v+i)_+$ at $v=n-Z_8$ bounds $b_8$ below.
  This product of nonnegative increasing convex factors is convex
  and vanishes at all negative integers. Using $Z_6\ge6l$ bounds
  $b_6$ above by $\beta^6 n^{11}/11!$. Hence
  $$
   \frac{b_8}{b_6}\ge\frac{\beta^2}{32760}
     \frac{\prod_{i=-7}^7(n-16l^2/9+i)}{n^{11}} .
  $$
  Each offset from $n$ is negative, so the bound increases in $n$.
  At $8l^2$ the center is $56l^2/9\ge56$. Pair opposite offsets,
  use $\sum_{i=1}^7 i^2=140$ and $\pi^4>81$. The bound exceeds
  $81(56/9)^{15}(1-140/56^2)/(32760\cdot8^{11})>0.22$.
  Thus $D_8 b_8/8>|D_6|b_6/6$.
* For $l=2$, $P(t/a)=t^2/(1-t)^2$ and $b_j=\binom{n-1}{2j-1}$.
  Up to $n=28$ use $b_6/b_5=(n-10)(n-11)/110\le306/110$.
  From $29$ use $b_8/b_6=(n-12)(n-13)(n-14)(n-15)/32760\ge
  17\cdot16\cdot15\cdot14/32760$. The same two comparisons suffice.

## A direct continuous check

The Brownian conclusion already follows by the tightness argument
for convolution roots in [§6](holonomy-exit-walk.md#6-which-clocks-split-into-independent-sums).
Here is an independent check that exhibits a nonnegative jump density.
At Laplace argument $z=x^2/2$ the transform is
$$
 F(z)=\frac{\cosh(2x)(2\cosh(4x)+11)}{13\cosh(8x)}.
$$
Put $s=4\operatorname{arcosh}(11/2)/\pi\in(3,3.1)$ and
$c=(\pi/16)^2/2$. Apply the [sine and cosine products](https://dlmf.nist.gov/4.22)
to the numerator and denominator. In the second numerator factor
use the product of $\cosh(2x\pm\operatorname{arcosh}(11/2)/2)$,
divided by its value at zero. Pair opposite shifts at each index.
In factors $1+z/(c p^2)$ the numerator indices are $r,r\pm is$ for
$r=4+8j$, $j\ge0$. Denominator indices are the positive odd integers.
All squared indices have positive real part. Therefore
$$
 -\log F(z)=\int_0^\infty (1-e^{-zt/c})H(t)\frac{dt}{t},
$$
$$
 H(t)=\sum_{j\ge0}\left(
   \sum_{q\in\{1,3,5\}+6j}e^{-q^2t}
   -e^{-r^2t}-2e^{-(r^2-s^2)t}\cos(2rst)\right).
$$
Differentiate in $z$ and integrate back from zero. Absolute convergence
after weighting follows from $\sum_p1/\Re(p^2)<\infty$.

For $j\ge1$, $r^2-s^2>(5+6j)^2$, so each block is nonnegative.
For $j=0$, $e^{-t}+e^{-9t}\ge2e^{-5t}$ and the conjugate pair
costs at most $2e^{-6t}$. The remaining deficit is at most
$e^{-16t}-e^{-25t}\le9te^{-16t}\le9e^{-5t}/(11e)$.

1. If $t\ge1/6$, use $2(1-e^{-1/6})>9/(11e)$.
2. If $1/36\le t\le1/6$, then $2/3\le8st\le4.14$,
   so $\cos(8st)<0.8$. The first two terms leave at least
   $0.4e^{-5t}$ after the conjugate pair.
3. For $0<t\le1/36$ use one spare difference from $j=1$.
   Convexity gives $e^{-49t}-e^{-134t}\ge85te^{-91.5t}
   \ge9te^{-16t}$.

Thus $H\ge0$. On dyadic intervals of $t$ use independent Poisson
jumps of size $t/c$ with intensity $H(t)\,dt/t$. The expected sum
is finite by the same reciprocal bound. Dividing intensities by
any positive integer gives the desired roots. The transition as
the initial weight ratio varies on each finer grid remains open.
