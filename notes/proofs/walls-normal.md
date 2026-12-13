# Supporting normals for fivefold displacements

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $d_j=\zeta^j$ for a primitive fifth root of unity and
$P=\sum_j a_jd_j$, where $0\ne a\in\mathbb Z^5$ has coordinate sum zero.
If $|P|<1/2$, there is a normal $\nu$ whose score $f(z)=\Re(z\bar\nu)$ satisfies
$$
f(P)>0,\qquad f(d_i)<0,\qquad f(d_j)<0
\quad\text{for some } a_i>0>a_j.
$$
This is [exists_exposing_normal](../../TDCSG/Walls/Normal.lean).

There are at least two positive coefficients. Otherwise the sole positive
coefficient $a_i$ gives
$$
\Re(P\bar d_i)=\sum_j a_j(\Re(d_j\bar d_i)-1/2)\ge a_i/2\ge1/2,
$$
since each other direction has real component at most $1/2$ along $d_i$.
Applying the argument to $-a$ gives two negative coefficients as well.

The projection is injective on the weight-zero layer, so $P\ne0$.
At most one $s_j=\Im(d_j\bar P)$ vanishes since no two fifth roots are collinear
with the origin. Reverse all scores if necessary so that some $a_i>0$ has $s_i<0$.
If some $a_j<0$ also has $s_j<0$, we have a pair. Otherwise all negative
coefficients have nonnegative scores, at least one strictly positive.
Since $\sum a_js_j=0$ and $a_is_i<0$, some product is strictly positive.
It must come from a positive coefficient with positive score.
Thus two coefficients of opposite sign have scores of the same strict sign.

Choose $u=\pm\mathrm iP$ to make these two scores negative. Then
$\nu=u+tP$ preserves both strict inequalities for all sufficiently small
$t>0$, and $f(P)=t|P|^2>0$.

## Arbitrary displacements

For every nonzero weight-zero label,
[exists_terminal_normal](../../TDCSG/Walls/Normal.lean) gives
$$
f(P)>0,\qquad f(d_i)<f(P),\qquad f(d_j)<0
\quad\text{for some } a_i>0>a_j.
$$
The preceding transverse argument still works if each coefficient sign has
at least one direction with $s_j\ne0$.

Suppose instead that all positive coefficients have vanishing transverse
score. Only one index $i$ can do this. We have $a_i\ge2$, since $a_i=1$
would force $a=e_i-e_j$ with $d_j$ parallel to $d_i$, which is impossible.
In the projection bound above the inequality is strict, since there is a
negative coefficient and all the other real components are strictly below
$1/2$. Thus $P=\lambda d_i$ with $\lambda>a_i/2\ge1$.
Every score positive on $P$ now satisfies $0<f(d_i)<f(P)$.
Pick a negative coefficient and tilt the perpendicular normal as before to
make its direction score strictly negative.

If instead all negative coefficients have vanishing transverse score, apply
the same argument to $-a$. The sole negative direction then scores negatively
for every score positive on $P$. Tilt to make a positive direction score
negatively as well.

## From strict exposure to a jump

For any order above one, suppose the last test centre $p$ has strictly higher
score than every earlier centre. Put $v=\nu/|\nu|$. At $x=p+rv$, the projection
of $x-c$ onto $v$ exceeds $r$ for every earlier centre $c$. Hence the entire
prefix is active and the last test is exactly at distance $r$. The
[terminal jump lemma](../../TDCSG/Walls/NormalActive.lean) applies the exterior
discontinuity criterion there for every $r>0$.
