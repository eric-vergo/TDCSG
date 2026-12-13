# Repeated points and bounded hits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Put $\tau=\varphi-1$ and take positive integers $p,q$. At stage $k$ the
observer at $c$ records $z$ if $c+2\tau^kz$ is [observable](walls-intrinsic.md)
with at most $2\lfloor p F_{k+2}/q\rfloor$ switches. Write $K=\mathbb Q(\zeta)$
for the fifth cyclotomic field.

The [period classification](walls-observer-period.md) says a single positive
period works eventually on every bounded patch exactly when $c\in K$. The starting stage can depend on the patch radius. The
comparison holds even if the positive disk radii at the two stages differ.

## Why one repeated point suffices

Every observable centre lies in $K$, as does $\tau=\zeta+\zeta^4$.
If a point $z$ recurs at stages $k\ne l$, put $x_j=c+2\tau^jz$. Then
$$
c=\frac{\tau^k x_l-\tau^l x_k}{\tau^k-\tau^l}\in K.
$$
This [argument](../../TDCSG/Walls/Observer.lean) covers $z=0$ and arbitrary
switch budgets.

A bounded patch cannot stay empty at every radius. In fact one radius
and starting stage work for all observers with $|c|\le B$. Put
$x=(c+1)/2$ and $\varepsilon=1/(5q)$. By [relative density](../../TDCSG/Walls/ModelDensity.lean)
there is a fixed $R$ and a weight-zero label $a$ at each stage with
$|P(a)-x/\tau^k|\le R$ and $|P^*(a)|<\varepsilon$.
For $d=T^ka$ the physical norm is at most $(B+1)/2+R$ and the internal
norm is at most $\varphi^k\varepsilon$. Eventually both are bounded by
the latter quantity. Parseval bounds each coordinate by the sum of
the two norms, so
$$
q L(d)\le 10 q\varphi^k\varepsilon=2\varphi^k\le 2pF_{k+2}.
$$
The evenness of $L(d)$ recovers the exact floor. Thus $P(a)-x/\tau^k$
is a left-layer hit inside this fixed ball. Any eventual period on the
ball repeats at least one point.

## The arithmetic of a field observer

For $c\in K$ choose $D>0$ divisible by five with $Dx=P(b)$ for a
weight-zero label $b$. Such a denominator exists because the rotation
factor is algebraic, so $x$ is a rational polynomial in it. Clear the
rational denominators and use $5\zeta^i=P(5e_i-\mathbf1)$ term by term.
The same $D$ works at $-c$ since $D(1-x)=D-P(b)$.

Conversely, such a representation gives $c=2P(b)/D-1\in K$.

## Fixed offsets

For the [length test](../../TDCSG/Walls/ObserverParity.lean),
write the sum of absolute values as the maximum over all choices of
coordinate signs. For fixed parity and signs each inequality takes the
form $uF_k+vF_{k+1}+w\le0$ after shifting the stage by one. The coefficients
are integers. Division by $F_k$ gives limit $u+v\varphi$, nonzero unless
$u=v=0$. In that case $w$ decides the inequality at every stage.
