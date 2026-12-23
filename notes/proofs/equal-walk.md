# A sharp constant for dominant masks and a cubic bound for equal triples

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $c$ be absolutely summable on the complex plane with counting measure.
For a finite set $A$ of positions and complex weights $w$, assume
$$
 \sum_x |c(x)|\le M,\qquad
 \left|\sum_{a\in A}w(a)c(z-a)\right|\le\varepsilon
 \quad\text{for every }z.
$$

* **Any number of taps.** If $t\in A$ and
  $|w(t)|\ge\sum_{a\ne t}|w(a)|$, then
  $|w(t)|\,|c(x)|^3\le\varepsilon M^2$ for every $x$.
  The constant one is sharp. A unit point mass and weights $1,1/2,1/2$
  at $0,1,3$ attain equality. The [uneven three-tap obstruction](three-translation-bound.md)
  already excludes smaller natural powers for this family.
  [`dominant` and `dominant_attained`](../../TDCSG/Walls/MaskEqualSharp.lean)
* **Three equal moduli.** For $A=\{a,b,d\}$ with three distinct taps
  of common modulus $u$, we have $u|c(x)|^3\le3\varepsilon M^2$.
  If no tap is the midpoint of the other two, the constant drops to two.
  [`equal_bound` and `off_progression`](../../TDCSG/Walls/MaskEqual.lean)

The equal-modulus result permits arbitrary phases. For the fixed mask
$1,\omega,\omega^2$ at $0,1,3$ with $\omega$ a primitive cube root,
[`equal_lower`](../../TDCSG/Walls/MaskEqual.lean) rules out a linear
bound even on finite signals of mass at most one. Its residual is a sum
of three first differences with coefficients of modulus one. Keeping
the phases in the cubic identity yields [a uniform quadratic bound](mask-variance.md)
$u|c(x)|^2\le16\varepsilon M$. The cubic estimates here give smaller
constants when expressed with the third power. The unequal-weight
strict triangle examples use different coefficients.

## Why two sets suffice

Write $F(B)=\sum_{x\in B}f(x)$ for $f\ge0$ summable of mass at most $M$.
Suppose each pair of finite sets $B,C$ admits a common nonzero shift $h$
with
$$
 F(B)+F(C)\le (|B|+|C|)\delta+F(B+h)+F(C+h).
$$
Then $f(x)^3\le\delta M^2$.
[`pair_transfer`](../../TDCSG/Walls/MaskEqualSharp.lean)
applies even when $h$ depends on both sets. In the dominant case use
$f=|c|$ and $\delta=\varepsilon/|w(t)|$ if the denominator is positive.
Sum the triangle inequality over both sets and choose a shift maximizing
their combined translated mass among $t-a$ for $a\ne t$. An extra nonzero
candidate covers an empty list.

Let $S_n$ be the largest $F(B)$ with $|B|=n$, and put
$g_n=2S_n-S_{n-1}-S_{n+1}$ for $n\ge1$. The maxima can be chosen nested
by taking successive largest remaining values. Positive superlevel sets
are finite by summability. For any nonempty $B$ the translate $B+h$
contains a new point, since translation changes the sum of the positions.
Moving one new point into $B$ gives
$F(B+h)+F(B)\le S_{n-1}+S_{n+1}$. Testing a maximizing $B$ against the
empty set yields $g_n\le n\delta$.

Now take nested maximizing sets $B\subset C$ of sizes $n,n+1$.
Either $B+h$ escapes $C$ or $B$ escapes $C+h$. Otherwise $C$ and $C+h$
both contain $B\cup(B+h)$ and hence coincide. In the first case
$F(B+h)+F(C)\le S_{n-1}+S_{n+2}$ by the same exchange. Thus the two
losses are at least $g_n+g_{n+1}$ and $g_{n+1}$. In the second case
they are at least $g_n$ and $g_n+g_{n+1}$. Combining with the single
bounds gives
$$
 g_n+g_{n+1}\le (3n+2)\delta/2.
$$

Put $p=f(x)>0$ and $r=M/p\ge1$. Summing these paired bounds gives
$p\le S_{k+1}-S_k+(3k^2+4k+1)\delta/8$. Starting with
$2p\le S_2+\delta$ and $3p\le S_3+7\delta/2$, this yields
$$
 np\le M+L_n\delta,\quad
 L_2=1,\quad L_n=(2n^3+n^2-n-4)/16\quad(n\ge3).
$$
Choose $n=2$ for $r\le29/18$, otherwise
$n=\max(3,\lfloor3r/2+1/2\rfloor)$. The integer estimate
`select_size` proves $n>r$ and $L_n\le(n-r)r^2$ including the rounding
cases, so $p\le r^2\delta$. With only a separate shift for each single
set, [`transfer`](../../TDCSG/Walls/MaskEqualWalk.lean) instead gives
constant $9/8$ by interpolating consecutive sizes.

For comparison, [Steinerberger's discrete rearrangement theorem](https://arxiv.org/pdf/2209.06765)
uses nested edge-boundary minimizers to control a graph gradient in
$L^1$. Here the nested sets maximize signal mass and the shift comparison
requires only the one-point exchanges proved in Lean.

## Equal moduli

Let $X,Y,Z$ be the three weighted translation operators. They commute and
$$
 (X+Y+Z)(X^2+Y^2+Z^2-XY-XZ-YZ)=X^3+Y^3+Z^3-3XYZ.
$$
At $z=x+a+b+d$ the last term reads $c(x)$ times a coefficient of
modulus $3u^3$. For $u>0$ the six residual readings therefore give
$$
 3f(x)\le 6\varepsilon/u+f(x+b+d-2a)+f(x+a+d-2b)+f(x+a+b-2d).
$$
Cancel a zero shift if present. At least two shifts remain. Summing
over both test sets and choosing the best remaining shift gives
$\delta=3\varepsilon/u$ with a midpoint and $2\varepsilon/u$ otherwise.
For general unequal moduli the three cubic coefficients can outweigh
the central term. Extending the upper bound to arbitrary strict triangles
is still open.

Run `lake build TDCSG.Walls` and `lake env lean scripts/walls/MaskEqual.lean`.
The [public checks](../../scripts/walls/MaskEqual.lean) cover noncollinear
and collinear supports, a midpoint, four taps at dominance equality,
total collision, and the axioms of the public results.
