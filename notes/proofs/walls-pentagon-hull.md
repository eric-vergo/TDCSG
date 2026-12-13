# Five inequalities for the regular pentagon

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $v_i=\zeta^i$ for the five unit vertices, with indices modulo five,
and $C_i(z)=\operatorname{Re}(z\overline{v_i})$ for the component of $z$
along $v_i$. The [closed pentagon](../../TDCSG/Walls/PentagonHull.lean)
has the description
$$
z\in\operatorname{conv}\{v_0,\ldots,v_4\}
\quad\Longleftrightarrow\quad C_i(z)\ge-\varphi/2\quad\text{for every }i.
$$

The values of $C_i$ on the vertices are $1$ at $v_i$,
$(\varphi-1)/2$ at the two neighbours, and $-\varphi/2$ at the
two opposite vertices. Linearity gives the forward implication.

For the converse choose $i$ minimizing $C_i(z)$ and set $d=(2\varphi-1)/2$.
The two numbers
$$
a=\frac{C_{i+1}(z)-C_i(z)}{d},\qquad
b=\frac{C_{i-1}(z)-C_i(z)}{d}
$$
are nonnegative. The identity $v_{i+1}+v_{i-1}=(\varphi-1)v_i$
and $\varphi^2=\varphi+1$ give
$$
-\frac{\varphi}{2}(a+b)=C_i(z).
$$
Thus $a+b\le 1$. Put $w=a v_{i+2}+b v_{i+3}$. The vertex values
give $C_i(w)=C_i(z)$ and $C_{i+1}(w)=C_i(w)+da=C_{i+1}(z)$.
These two components determine the point because the two directions
are linearly independent over the reals. Consequently $z=w$ is a convex
combination of the two opposite vertices and the origin with weights
$a,b,1-a-b$. The origin itself is the average of all five vertices.
Equality on the supporting line gives $a+b=1$, so the whole edge is included.
