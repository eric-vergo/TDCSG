# Linear counting from a local transverse bound

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Write $P(a)=\sum_j a_j\zeta^j$ and $I(a)=\sum_j a_j\zeta^{2j}$ for the
physical and internal projections of an integer label with five coordinates.
Let $s=|1-\zeta|$, $\ell=|1-\zeta^2|$ and $\varphi=(1+\sqrt 5)/2$.

For each natural budget $M$, suppose $S_M$ is contained in the radius-$R$
disk about zero and each $x\in S_M$ has a representation
$x=\zeta^d p+P(a)$ with $d\in\{0,1,2,3,4\}$ and $|I(a)|\le \ell M$.
Suppose there are fixed $D,C>0$ and a nonzero $v\in\mathbb C$ such that
for $x,y\in S_M$ at distance less than $D$,
$$
 |x-y|\le C\left|\operatorname{Im}\frac{x-y}{v}\right|.
$$
Then $S_M$ is finite with at most $K(M+1)$ points for a single natural $K$.
The theorem is `TDCSG.Five.Label.exists_linear_bound` and supplies the
counting step for the [synchronized block argument](walls-block.md).
[Lean proof](../../TDCSG/Walls/BlockCount.lean)

## Reciprocal spacing

Two distinct points with the same phase have difference $P(a)$ with
$|I(a)|\le 2\ell M$, by subtracting their labels. Form $b$ by multiplying
$a$ by five and subtracting the constant label whose entries are all
$\sum_j a_j$. Then $b$ has weight zero, $P(b)=5P(a)\ne0$, and
$I(b)=5I(a)$. Both projections kill constant labels because the five
powers of $\zeta$ sum to zero and doubling permutes their exponents.

Choose the least $k\ge0$ with $10M<\varphi^{k+1}$. Then
$|I(b)|\le 10\ell M<\ell\varphi^{k+1}$, so
`internal_lower_of_proj_lt` gives $|P(b)|\ge s(\varphi-1)^k=s/\varphi^k$.
For $k>0$ minimality gives $\varphi^k\le10M$. For $k=0$ the power is one.
Thus in every case
$$
 |P(a)|\ge \frac{s}{50(M+1)}.
$$
[Golden projection bound](../../TDCSG/Walls/Golden.lean)

## Counting the transverse coordinates

Cover the closed radius-$R$ disk by balls of radius $D/2$ with a finite
set $T$ of centres. Assign each point one covering centre and one lift
phase. Points in the same ball are at distance less than $D$. The
transverse inequality and the spacing bound then give a gap of at least
$\delta_M=s/(50C(M+1))$ between the transverse coordinates of distinct
points with the same assigned centre and phase.

Set $B=|R|/|v|$ and $w=s/(50C)$. The transverse coordinate
$\operatorname{Im}(x/v)$ lies in $[-B,B]$. Shift by $B$, divide by
$\delta_M$, and round down to obtain a bin index. Equal bin indices
imply a coordinate difference of strictly less than $\delta_M$. Choose
any natural $L>2B/w$. The bin indices are less than $L(M+1)$, so the
phase, centre and bin determine the point among at most
$5|T|L(M+1)$ choices.
