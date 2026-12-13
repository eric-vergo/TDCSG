# A single shift decides every boundary tie

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a weight-zero label $a$ and a fixed stage $k$, the
[alternating subset test](../../TDCSG/Walls/ObserverOffset.lean) is
equivalent, for all sufficiently small $\varepsilon>0$, to
$$
G^*\big(P^*(a)+(-1)^k\varepsilon\big)\le 2(1+\varphi).
$$
Here $G^*$ is the [internal decagon gauge](walls-decagon.md).
The bound on $\varepsilon$ may depend on $a$.

## The active inequalities

Write $C_i(z)=\operatorname{Re}(z\zeta^{-i})$ and
$f_j(z)=2C_{2j}(z)/\sqrt5$. For each index set $S$ let
$H_S(z)=\sum_{j\in S} f_j(z)$. The five terms sum to zero, so their
absolute sum equals twice the largest subset sum. At $z=P^*(a)$,
$H_S$ is exactly the residual sum in the alternating test.

Suppose $z$ is in the closed window and $|H_S(z)|=1+\varphi$.
If $0\notin S$, then $S$ must contain 1 or 4. Indeed, each term
has magnitude at most $\varphi$ by the decagon strips, and
$f_2+f_3=(\varphi-1)f_0$. This also rules out the pair $\{2,3\}$.

The five derivatives in the positive real direction are
$$
\frac1{\sqrt5}(2,-\varphi,\varphi-1,\varphi-1,-\varphi).
$$
A single negative entry dominates the two smaller positive ones together.
Thus $H_S(1)<0$ for a tight subset omitting zero. Taking complements
shows $H_S(1)>0$ for a tight subset containing zero.

## The one-sided decision

At equality $H_S(z)=1+\varphi$, the shifted test accepts exactly when
$(-1)^kH_S(1)\le0$. This means $0\in S$ precisely when $k$ is odd.
Strict inequalities in either direction persist for sufficiently small
shifts. There are only finitely many subsets, so the [same shift](../../TDCSG/Walls/OffsetShift.lean)
decides every test for the label simultaneously. Outside the closed
window a strict violation persists and both tests reject.
