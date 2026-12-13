# Exact patches at rational Fibonacci budgets

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the [fivefold label notation](walls-switch.md), with $\tau=\varphi-1$.
Fix integers $p\ge0$, $q>0$ and use at most
$m_k=\lfloor pF_{k+2}/q\rfloor$ complete [run pairs](walls-path.md).
Translate the initial left centre to zero and divide the displacements by
$2\tau^k$. Write $S_k$ for the resulting set of next left test centres.

**For every fixed radius $R$, all sufficiently large $k$ give**
$$
S_k\cap\overline B(0,R)=S\cap\overline B(0,R),
$$
where the [limiting pattern](../../TDCSG/Walls/WindowGauge.lean) is
$$
S=\{P(a): a\in\mathbb Z^5,\ \sum_j a_j=0,\ qG(a)\le 2p(2+\tau)\},
\qquad G(a)=\sum_j|\tau a_j-(Ta)_j|.
$$
Equivalently, the [closed decagon](../../TDCSG/Walls/DecagonRegular.lean)
in the internal plane is given by the five strips
$$
q\,|\operatorname{Re}(P^*(a)\zeta^{-j})|\le p\varphi\sqrt5/2.
$$
The window reduces to the origin for $p=0$. Its boundary contains
internal projections exactly when $q$ divides $p$.
In particular $p/q=1$ has boundary points, while $p/q=3/2$ has none.

The budget counts literal pulled tests of unrestricted forward words.
A point on a test circle gives a visible local cut when the preceding
tests pass there. The patch equality supplies no such condition on the
preceding tests and gives no depth bound for the separate visibility
construction.

## The boundary decision

Since $T(I+T)=I$ on the weight-zero layer, $T^k$ permutes that layer.
Moreover $P(T^ka)=\tau^k P(a)$. Hence a fixed $P(a)$ belongs to $S_k$
exactly when $L(T^ka)\le 2m_k$. The length of a zero-sum label is twice
the sum of its positive coordinates, so this is equivalent to
$qL(T^ka)\le 2pF_{k+2}$, with no rounding error.

For $k\ge1$, the identity $T^2+T=I$ gives
$$
T^ka=(-1)^k(F_{k-1}a-F_k Ta).
$$
Divide the length inequality by $F_k$ and put $t=F_{k-1}/F_k$. The test is
$$
q\sum_j |t a_j-(Ta)_j|\le 2p(2+t).
$$
For each of the 32 choices of signs $s_j=\pm1$ the corresponding linear
inequality is
$$
t\left(q\sum_j s_j a_j-2p\right)\le q\sum_j s_j(Ta)_j+4p.
$$
All 32 must hold. At $t=\tau$ a strict inequality in either direction
persists in a neighbourhood. Equality forces both integer coefficients
to vanish by irrationality, so that inequality holds for every $t$.
The finite conjunction therefore has constant truth value near $\tau$.
As $F_{k-1}/F_k\to\tau$, this proves [eventual membership](../../TDCSG/Walls/WindowLimit.lean)
even at every boundary label.

## From one label to the whole patch

Every accepted label satisfies
$$
\varphi^k |P^*(a)|=|P^*(T^ka)|\le L(T^ka)
\le 2pF_{k+2}\le 2p\varphi^{k+1},
$$
where $F_k+\varphi F_{k+1}=\varphi^{k+1}$ gives the last inequality.
The same bound $|P^*(a)|\le 2p\varphi$ holds for limiting labels by
eventual membership. Together with $|P(a)|\le R$, Parseval bounds the sum
of squares of the integer coordinates. Only finitely many labels remain.
Their finitely many stabilization thresholds give a common threshold,
proving [exact equality on the ball](../../TDCSG/Walls/WindowPattern.lean).
