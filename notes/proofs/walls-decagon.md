# The decagonal window and its boundary

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the [fivefold label conventions](walls-golden.md) and write
$u_i=e_i-e_{i+1}$, $\tau=\varphi-1$. Define the residuals and gauge by

$$
r_j=\tau a_j-(Ta)_j,\qquad L(a)=\sum_j |r_j|.
$$

For integers $p,q>0$, the [limiting pattern](walls-window.md) at scale $p/q$
contains the physical projections of weight-zero labels satisfying
$qL(a)\le 2p(2+\tau)$. Its internal window is a closed regular decagon.
Its boundary contains an internal projection of a weight-zero label **exactly when
$q$ divides $p$**. At integer scale $n$ the five-point configuration
$\{nP(u_i):i\in\mathbb Z/5\}$ occurs only at the origin.

## From a sum to ten sides

Write $C_i(z)=\operatorname{Re}(z\zeta^{-i})$.
The real parts of $1,\zeta^{\pm1},\zeta^{\pm2}$ are $1,\tau/2,-\varphi/2$.
Inserting these values into the internal projection and using zero weight gives
$\sqrt5\,r_j=2C_{2j}(P^*(a))$.
Since doubling permutes the indices, the gauge equals $G(P^*(a))$, where

$$
G(z)=\frac{2}{\sqrt5}\sum_i |C_i(z)|
    =\frac{4\varphi}{\sqrt5}\max_i |C_i(z)|.
$$

For the second equality, the five components sum to zero. Thus half their
absolute sum is the largest absolute subset sum, attained on the nonnegative
indices. Passing to complements reduces the maximum to subsets of size at most
two. Singletons are bounded by $M=\max_i |C_i(z)|$. Neighboring pairs give
$C_{i+2}+C_{i+3}=-\varphi C_i$ and the remaining pairs give
$C_{i+1}+C_{i+4}=\tau C_i$. The largest absolute sum is therefore $\varphi M$.

The [decagon theorem](../../TDCSG/Walls/Decagon.lean) states the exact inequalities.
The window is the intersection of five strips
$q|C_i(z)|\le pA$, where the base apothem (distance from the center to a side) is
$A=\varphi\sqrt5/2=1+\varphi/2$. The ten outward normals are the signed fifth roots of unity.

## The boundary test

The residuals sum to zero because both $a$ and $Ta$ have zero weight.
Consequently $L(a)$ is twice the sum of the nonnegative residuals,
so $L(a)=2(m+n\varphi)$ for integers $m,n$. If $qL(a)=2p(2+\tau)$,
irrationality forces $qm=qn=p$. Conversely each $P^*(u_i)$ is a vertex:
it satisfies the five strips at base scale, with components $A$ at $2i$
and $-A$ at $2(i+1)$. Scaling $u_i$ by an integer realizes the corresponding
boundary value. In particular the scale $3/2$ gives a decagon of apothem
$3(2+\varphi)/4$ with no boundary hits.
See [the rational criterion](../../TDCSG/Walls/DecagonRegular.lean).

## A finite configuration with one occurrence

Suppose all five points $z+nP(u_i)$ belong to the pattern at integer scale $n>0$.
Subtracting one known root displacement gives a weight-zero lift $a$ of $z$.
Injectivity on that layer identifies the five lifts as $a+nu_i$.
For each $i$, the strip with normal $\zeta^{2i}$ gives opposite bounds from
$u_i$ and $u_{i-1}$. Hence $C_{2i}(P^*(a))=0$.
Thus $\tau a_i=(Ta)_i$, forcing $a_i=0$ by irrationality. We obtain $z=0$.

The [unit-scale result](../../TDCSG/Walls/DecagonOrigin.lean) also counts the
ten distinct points $\pm P(u_i)$ and proves the uniqueness of their translate.
Since a patch containing the five positive points can occur only once, these
integer-scale patterns fail repetitivity under translations. The arithmetic
boundary test alone gives no converse about repetitivity at other scales.
