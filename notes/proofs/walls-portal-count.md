# Counting critical portal frames

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [portal sets](../../TDCSG/Walls/Portal.lean) record two types of
orbit points. The strip contains all frames over labels between two
coordinate cuts, with one extra layer. The bad set contains the points
whose frames can cross a cut near a lens tip. The two counts need
different estimates. The strip must be small compared with the area of
a square grid, while the bad set needs to be small even compared with
the side length.

## Two coordinates control a bounded projection

Write $P$ for physical projection and $R=\sqrt{3+\varphi}$.
For $H\in\mathbb N$ consider the weight-zero differences $d$ with
$d_0=0$, $|d_1|\le H$ and $\|P(d)\|\le3$.
By taking the real part along direction $i$ one obtains

$$
\operatorname{Re}\big(P(d)\bar\zeta^i\big)
 = (1+\varphi/2)d_i + (\varphi-1/2)(d_{i-1}+d_{i+1}).
$$

Using $i=0,1$ bounds $|d_1+d_4|$ and $|d_0+d_2|$ by $3+2H$.
The weight then bounds $d_3$. In particular every coordinate has
absolute value at most $6+6H$, so the difference set $D_H$ is finite.
This argument applies for any centre of the physical window.

## Two cardinal bounds

[PortalCount](../../TDCSG/Walls/PortalCount.lean) proves the following
bounds for every centre $x$, every pair of levels $l,h$ and every
coordinate budget $M$.

* For the strip, fix a weight and the first two coordinates. Subtract
  one representative label in the window. Every difference lies in
  $D_0$, since the window has diameter $R<3$. There are two centres,
  five orientations, two weights, $\max(0,h-l+2)$ first coordinates and
  at most $2(M+2)$ second coordinates. Thus the number of frames is
  at most $C\max(0,h-l+2)(M+2)$ for $C=40|D_0|$.
* For the bad set, fix any positive integer $H$. Choose $\varepsilon>0$
  so that $2\varepsilon\le 3$ and no nonzero projection of $D_H$
  has norm below $2\varepsilon$. Fix a cut level, one of the four tips,
  the sign of the second coordinate and the quotient
  $\lfloor |a_1|/H\rfloor$. Two labels with these data within
  $\varepsilon$ of the chosen tip have difference in $D_H$ and
  projection difference smaller than $2\varepsilon$. Hence they agree
  by injectivity at fixed weight. With two levels, four tips, five
  orientations and two signs, at most $80(\lfloor M/H\rfloor+1)$
  forbidden points remain.

Both estimates include finiteness, so the use of natural-number
cardinality never relies on its default value for infinite sets.

## Choosing the square before the orbit

Let $B>0$ be a bound on the number of letters per edge, $J$ a bound on
the number of preimages per point, and $W$ the number of words to test
near a point. [PortalBudgets](../../TDCSG/Walls/PortalBudgets.lean)
first fixes

$$
L=3+J(1+C(2B+8)(3B+2)),\qquad H=1+80JW(3BL+1).
$$

Use the bad-set estimate at this $H$, then
[the bounded gaps between portal levels](../../TDCSG/Walls/PortalLevel.lean)
at the resulting tolerance. Call the gap bound $K$. Set
$n=H(K+1)$, $N=Ln$ and $M=3BN$. All these quantities are independent
of the seed. For each seed choose the levels within $K$ of
$-(B+2)n$ and $(B+2)n$. Both cuts lie at least $Bn$ away from zero,
and the strip width is at most $(2B+8)n$.

Now $M/H=3BL(K+1)$, so the forbidden points cost strictly less than
$n$ after multiplying by $JW$. The strip together with one extra point
costs strictly less than $N(N-n)$ after multiplying by $J$, since
$M+2\le(3B+2)N$ and $N(N-n)=(L-1)nN$. These are the two strict
inequalities needed to leave a good column and still exclude the
resulting good rows.
