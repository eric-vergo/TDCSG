# The shortest displacement at a switch budget

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $\zeta=e^{2\pi i/5}$, $\varphi=(1+\sqrt5)/2$, $\tau=\varphi-1$ and
$F_0=0,F_1=1$. For an integer label $a$ of coordinate sum zero write
$$
L(a)=\sum_j|a_j|,\quad P(a)=\sum_j a_j\zeta^j,\quad
P^*(a)=\sum_j a_j\zeta^{2j}.
$$
Let $(Ta)_j=a_{j+1}+a_{j-1}$ with indices modulo five.

For $F_{k+2}\le m<F_{k+3}$ the minimum of $|P(a)|$ over nonzero labels
with $L(a)\le 2m$ is **$|1-\zeta|\tau^k$**. The minimizers are exactly
$\pm T^k(e_i-e_{i+1})$. Their projections are distinct, since the five
powers of $\zeta$ are distinct and no two are antipodal. In the original
coordinates the displacement is $2P(a)$, so the minimum doubles.

## The exact cost of each candidate

Starting at $i$ and reading cyclically, the coordinates of $T^k(e_i-e_{i+1})$ are
$$
(-1)^k(F_{k+1},-F_{k+1},F_k,0,-F_k).
$$
Indeed $T$ takes $(x,-x,y,0,-y)$ to $-(x+y,-x-y,x,0,-x)$.
Thus [the length](../../TDCSG/Walls/SwitchLength.lean) is exactly
$2(F_{k+1}+F_k)=2F_{k+2}$. Also $P(Ta)=\tau P(a)$, giving the claimed norm.

## Excluding all competitors

The triangle inequality gives $|P^*(a)|\le L(a)$. The elementary bound
$$
2F_{k+3}\le \tfrac52\varphi^{k+1}
$$
holds at $k=0,1$ by $\varphi>8/5$ and propagates by the common additive
recurrence. Hence any competitor at most as far from zero lies in the
[two-level window](../../TDCSG/Walls/Golden.lean). To see the margin,
put $b=T^{-(k+1)}a$, using $T^{-1}=I+T$ on the zero-sum layer. Then
$|P(b)|\le |1-\zeta^2|$ and $|P^*(b)|\le 5/2$. Parseval gives
$$
\sum_j b_j^2\le \tfrac25(2+\varphi+25/4)<4.
$$
This integer is positive and even, so $b$ has one coordinate $1$, one
$-1$ and three zeros. A side of the pentagon gives level $k+1$, while
a diagonal becomes a signed side after one application of $T$, giving
level $k$. The first possibility costs $2F_{k+3}>2m$. This proves the
[exact cutoff](../../TDCSG/Walls/SwitchMinimum.lean), including equality
at the lower endpoint.
