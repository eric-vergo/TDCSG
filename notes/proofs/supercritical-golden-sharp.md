# The critical radius for the decagonal bridge is sharp

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $\eta=e^{i\pi/5}$, $\varphi=(1+\sqrt5)/2$, $D=2\varphi$ and
$R_0=2\sqrt{4-\sqrt5}$. The [golden bridge](supercritical-golden-bridge.md)
replaces short edges of length two between active vertices by paths of
long edges $D\eta^j$ inside a closed ball. For every $R\ge5/2$ this
works uniformly over centres and endpoints **if and only if**
$R\ge R_0$. In the open ball it fails at $R_0$, even with no bound on
path length. [Lean proof](../../TDCSG/Supercritical/GoldenBridgeSharp.lean)

## One witness for every smaller proposed threshold

Take the ball about zero and put

$$
b=2\varphi-2,\qquad c=b(1+\eta),\qquad p=-b,\qquad q=2-b.
$$

The endpoints of this short edge already have long neighbours at
radius $5/2$. Indeed $p+D=2$ and $q-D=-2b$, with $2b<5/2<R_0$.
Consider the union of three decagons

$$
T=\{2\eta^j,b\eta^j,c\eta^j:0\le j<10\}.
$$

Their squared radii are $4$, $8-4\varphi$ and $12-4\varphi$.
In particular $p\in T$, whereas $|q|<1$ excludes $q$. These are
the [tenfold trap](../../TDCSG/Supercritical/PolygonTrap.lean)
polygons scaled by $\varphi$. The following direct test works on the
long-edge graph itself.

## Which steps can leave a decagon?

Rotation by $\eta$ and negation preserve $T$. Thus it suffices to
show $D-u\in T$ whenever $u\in T$ and $|D-u|<R_0$.
Expanding the square gives

$$
|u|^2+12\varphi-16<4\varphi\operatorname{Re}u.
$$

Put $s_j=\operatorname{Re}\eta^j$. Off $j=0,1,9$ modulo ten,
$s_j\le(\varphi-1)/2$. Off $j=0,9$ the sum $s_j+s_{j+1}$ is at
most $(2\varphi-1)/2$. These follow from the decagonal cosines. For
the three kinds of $u$, the right side above is $8\varphi s_j$,
$8s_j$ and $8(s_j+s_{j+1})$, respectively. The bounds leave only
the following possibilities. The entries give $D-u$.

| $u$ | $j=0$ | $j=1$ | $j=9$ |
|---|---|---|---|
| $2\eta^j$ | $b$ | $2\eta^9$ | $2\eta$ |
| $b\eta^j$ | $2$ | $c\eta^9$ | $c$ |
| $c\eta^j$ | $b\eta^9$ | excluded | $b\eta$ |

The entries follow from $\eta+\eta^9=\varphi$ and $b(1+\varphi)=D$.
For the third decagon at $j=1$ the inequality becomes equality. This
is why the strict test matters.

Every long step from $T$ landing strictly inside radius $R_0$ stays
in $T$. Induction on path length now rules out a path from $p$ to
$q$ in the open ball and in every closed ball of radius
$5/2\le R<R_0$. This proves sharpness of the uniform threshold. The
argument makes no claim for individual radii below $5/2$.

The Lean statements are `bridge_iff` for the closed predicate
criterion and `strict_failure` for the open path obstruction.
`Sharp.trap_step` expresses the invariant for a single strict landing.
