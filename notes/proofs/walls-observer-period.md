# Which observers see repeating patches?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $p,q>0$ integral. At stage $k$, take the observable centres at
pair budget $\lfloor pF_{k+2}/q\rfloor$, subtract $c$ and divide by
$2\tau^k$, where $\tau=\varphi-1$. **A single positive shift repeats
every bounded patch eventually if and only if $c\in\mathbb Q(\zeta_5)$.**
The starting stage can depend on the observation ball. The disk radii
in the dynamics may vary independently over all positive values.

The [period theorem](../../TDCSG/Walls/ObserverPeriod.lean)
gives an even shift. It does not assert that this shift is minimal.

## Necessity

For each observer, [the bounded hit theorem](walls-observer.md)
supplies a fixed ball containing a point at every sufficiently large
stage. Take one such point $z$ once that ball repeats. For two distinct
stages $k,l$, both $x=c+2\tau^k z$ and $y=c+2\tau^l z$ are observable
centres and hence lie in the field. So does
$c=(\tau^k y-\tau^l x)/(\tau^k-\tau^l)$.

## Clearing the denominator

Suppose $c$ belongs to the field. Choose a positive multiple $D$ of
five and a weight-zero label $b$ with $P(b)=D(c+1)/2$. For the left
layer, the equation $c+2\tau^k z=-1+2P(d)$ becomes

$$
P(a)=Dz,\qquad T^k a+b=Dd.
$$

Here $T$ adds the two neighbouring coordinates. It permutes the
weight-zero lattice and scales $P$ by $\tau$, so $a=T^{-k}(Dd-b)$
exists and is unique. Conversely, a weight-zero $a$ projecting to
$Dz$ gives a valid centre exactly when

$$
T^k a+b\equiv0\pmod D,\qquad
q\|T^k a+b\|_1\le 2DpF_{k+2}.
$$

The congruence makes $d$ integral. Its coordinate sum is zero, so
$\|d\|_1$ is even and the inequality accounts for the floor exactly.
For the right layer replace $(c,z)$ by $(-c,-z)$ and use
$b'=(D/5)\Omega-b$, with $P(\Omega)=5$ as in the
[coset construction](walls-coset.md).

## One shift for both tests

On the finite set $(\mathbb Z/D\mathbb Z)^5$, two even powers of
$T$ must agree as maps. Their positive exponent difference $h$
therefore repeats the congruence from the smaller exponent onward,
for every label and either offset.

For the cost, write the norm as the maximum of all 32 signed sums
of the five coordinates. At stage $k+1$ use

$$
T^{k+1}a=(-1)^{k+1}(F_k a-F_{k+1}Ta).
$$

For each sign choice and fixed parity the test reduces to
$uF_k+vF_{k+1}+w\le0$ with integer coefficients. Dividing by $F_k$
gives limit $u+\varphi v$. If this vanishes, irrationality forces
$u=v=0$, leaving only the constant test $w\le0$. Thus even on the
window boundary the [cost decision](../../TDCSG/Walls/ObserverParity.lean)
eventually agrees at stages separated by $h$.

Finally, a point in the ball of radius $R$ has $\|P(a)\|\le DR$.
At any stage passing the cost test,

$$
\|T^k a\|_1\le 2DpF_{k+2}+\|b\|_1
\le 2(Dp+\|b\|_1)F_{k+2}.
$$

The [internal bound](../../TDCSG/Walls/WindowPattern.lean) gives
$\|P^\star(a)\|\le 2(Dp+\|b\|_1)\varphi$. The two projection bounds
leave [finitely many labels](../../TDCSG/Physics/Lattice.lean).
Take a common threshold over those labels for each offset. Every
other label fails at both stages, which proves equality of the full
patches.
