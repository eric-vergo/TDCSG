# Horizontal clearance on the two middle levels

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a [generic shift](walls-penrose-generic.md) $u$ and put
$\tau=\varphi-1$. Take all incident labels of weights 2 and 3.
For such a label $a$ put $g(a)=-1$ at weight 2 and $g(a)=1$ at weight 3.
At every radius $0<r<2\tau$, the point $2P(a)+rg(a)$ lies on the circle
about $2P(a)$ and strictly outside every other closed disk of the same
radius about a middle-level centre. The direction depends only on the
weight.

## The short differences

Let $d=b-a$ with distinct labels ordered by increasing weight and put
$w=\sum_j d_j\in\{0,1\}$. Suppose $|P(d)|<2\tau$. The
[short-vector classification](../../TDCSG/Walls/DeepShort.lean) uses
$$
e=d+Td-w\mathbf1,\quad \sum_j e_j=-2w,\quad
d=Te+w\mathbf1,\quad P(e)=\varphi P(d),\quad I(d)=-\varphi I(e),
$$
where $I$ denotes internal projection. Both shifted internal points lie
in pentagons of circumradius $\varphi$, so $|I(d)|\le2\varphi$.
Consequently $|P(e)|<2$ and $|I(e)|\le2$. Parseval gives
$$
5\sum_j e_j^2=4w^2+2|P(e)|^2+2|I(e)|^2<20.
$$
The squared length is even by parity of the weight, and $e\ne0$.
Thus exactly two coordinates are nonzero, each of absolute value one.

Write $C_i(z)=\operatorname{Re}(z\zeta^{-i})$. On level 2 the shifted
internal point has components in $[-\varphi,\varphi^2/2)$ and on level
3 in $(-\varphi^2/2,\varphi]$. Strictness at the supporting lines is
where genericity enters.

* At equal weights, $e$ is a difference of basis vectors. Adjacent
  indices $j,j+1$ would give $C_{2j}(I(d))=-\varphi(1+\varphi/2)$
  in one orientation, contradicting the strict bound on same-level
  differences. The remaining diagonal pairs yield signed adjacent
  roots for $d$.
* From level 2 to 3, $e$ is a negative sum of two basis vectors.
  Indices $j,j+2$ would give $I(d)=-\varphi^2\zeta^{2j+2}$, violating
  the strict lower bound $-\varphi^2$ for this component. Adjacent
  indices $j,j+1$ instead give $d=e_{j+3}$.

## The distance estimate

Put $D=P(b)-P(a)$, now allowing either order. For $|D|\ge2\tau$
the reverse triangle inequality gives $|2D-rg(a)|\ge2|D|-r>r$.
Otherwise [squaring the distance](../../TDCSG/Walls/DeepClearance.lean)
reduces the claim to
$$
r\operatorname{Re}(D\overline{g(a)})<|D|^2.
$$
Across levels the component is at most $\varphi/2$, and
$2\tau\varphi/2=1=|D|^2$. At equal weights the component is at most
$(2\varphi-1)/2$ by the five vertex coordinates, and
$\tau(2\varphi-1)=3-\varphi=|D|^2$. The strict radius inequality
therefore gives strict clearance in both cases.
