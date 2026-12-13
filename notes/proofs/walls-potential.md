# Why the dual cells cover the plane

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix any internal shift $u$, allowing even a singular grid. Write $h_i(x)$
for the height of the grid point $x$ in family $i$. The labels incident
to $x$ satisfy $a_i-1\le h_i(x)\le a_i$. Their physical projections
have convex hull $D(x)$, the dual cell.

**Every point $y$ belongs to $D(x)$ at some crossing of two or more
families.** The proof uses a [potential](../../TDCSG/Walls/PentagridPotential.lean)
and an [extremal minimizer](../../TDCSG/Walls/PentagridCoverage.lean).

## The slopes

For $n\in\mathbb Z$ put $L_n(t)=nt-n(n-1)/2$. Consecutive lines
intersect at $t=n$, and $L_n$ attains the upper envelope exactly on
$[n-1,n]$. Set
$$
F(x)=\sum_i L_{\lceil h_i(x)\rceil}(h_i(x)).
$$
Each label $a$ gives an affine function with slope $P(a)$ below $F$,
with equality exactly at its incident points. In particular, for any
$a$ incident to $x$,
$$
F(z)-F(x)\ge\operatorname{Re}((z-x)\overline{P(a)}),
$$
with equality precisely when $a$ is also incident to $z$.

Near $x$ the incident labels are a subset of those at $x$ since each
height can be kept between the neighbouring grid levels. Only finitely
many labels occur there. Hence each sufficiently small increment is
given by one of finitely many active slopes, which proves continuity.

## A crossing above the prescribed point

Minimize $F(x)-\operatorname{Re}(x\overline y)$ on the closed disk
of radius $R=5+|y|$. Among the minimizers take one of greatest norm.
The projection of the five heights is $5x/2$. Because each label
coordinate differs from its height by at most one, every incident label
satisfies $|P(a)-5x/2|\le5$. On the boundary we have
$$
\operatorname{Re}\big(x\overline{(P(a)-y)}\big)
\ge (5/2)R^2-R(5+|y|)>0.
$$
Moving a short distance inward thus strictly decreases the function.
The minimizer is interior.

If $y$ lay outside the compact convex set $D(x)$, strict separation
would give a direction $v$ in which all active slopes $P(a)-y$ have
negative component. A short move in that direction contradicts minimality.

Finally, away from crossings the incident labels can differ in at most
one coordinate. Choose a nonzero direction perpendicular to its unit
vector, or any direction when there is just one label. Along that direction
all active slopes agree. Two small opposite steps have opposite changes
in the function, hence both changes must vanish at a minimum. At least
one step increases the norm by the parallelogram identity, contradicting
the extremal choice. Thus $x$ is a crossing and $y\in D(x)$.
