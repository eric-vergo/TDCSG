# What the observer at 9 sees on the boundary

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $W_k$ be the uncoloured pattern seen from $9$ at budget $F_{k+2}$
in units of $2\tau^k$, where $\tau=\varphi-1$.
[Intersecting $W_k$ and $W_{k+2}$](../../TDCSG/Walls/ObserverOffset.lean)
recovers a window with alternating boundary conventions. The formula
holds exactly on each fixed ball for all sufficiently large $k$,
uniformly over all positive disk radii.

## The subset test

Write $\Omega=5e_0-(1,1,1,1,1)$, so $P(\Omega)=5=(9+1)/2$.
The [observer reindexing](walls-observer-period.md) gives the left
layer at $z=P(a)$ with $a$ of weight zero by the test
$\|T^k a+\Omega\|_1\le2F_{k+2}$. For a zero-sum vector, half its
length is the largest sum over any subset of its coordinates. We may
also negate the vector without changing its length.

Multiply by $(-1)^k$ and test every subset $S\subseteq\{0,\ldots,4\}$.
For $k\ge1$ the test becomes

$$
F_{k-1}\left(\sum_{j\in S}a_j-1\right)
-F_k\left(\sum_{j\in S}(Ta)_j+2\right)
+(-1)^k\sum_{j\in S}\Omega_j\le0.
$$

Dividing by $F_k$ gives the limiting comparison of
$\sum_{j\in S}(\tau a_j-(Ta)_j)$ with $2+\tau$. Strict inequalities
settle the finite decision eventually. Equality forces **both**
integer coefficients of the Fibonacci numbers to vanish because
$\tau$ is irrational. The signed offset decides the tie exactly.

Neither the empty nor the full subset can attain equality. For every
other subset the offset $5\mathbf 1_{0\in S}-|S|$ is positive precisely
when $0\in S$ and is never zero. Thus the window accepts equality
when $0\notin S$ at even stages and when $0\in S$ at odd stages.

The internal bound from the finite cost test also holds for each
label accepted by the limiting rule, since it passes at all sufficiently
large stages of that parity. Together with the physical bound this
leaves finitely many labels, so one threshold works throughout a ball.

## Removing the other layer

A right-layer point satisfies $9+2\tau^k z=1-2P(d)$. The weight-zero
label $b$ defined by $T^k b=\Omega-5(d+\Omega)$ therefore has
$P(b)=5z$ and belongs to the [right residue class](walls-coset.md)
at stage $k$. The classes at $k$ and $k+2$ are disjoint. Since $P$
is injective at fixed weight, no point can be in both right layers.
The left layers already agree on the ball, so the entire intersection
is exactly that common left patch.
