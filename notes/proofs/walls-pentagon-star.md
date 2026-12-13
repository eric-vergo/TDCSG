# Extracting the pentagonal window

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Write $d_i=\zeta^i$ for the five unit directions and $K$ for their closed convex
hull. Let $C_j(w)=\operatorname{Re}(w\overline{d_j})$ and
$A=\varphi\sqrt5/2=1+\varphi/2$. For a set $S$ in the physical plane, its
five-neighbor centers are the points $z$ such that $z-d_i\in S$ for every $i$.

The internal geometric identity is
$w\in K$ if and only if $|C_j(w-d_i^2)|\le A$ for every $i,j$.
For each $j$ choose $i$ with $2i=j$ modulo five. Then the strip inequality
gives $C_j(w)-1\ge -A$, hence $C_j(w)\ge -\varphi/2$. These are the five
supporting inequalities of $K$. Conversely, each vertex has component in
$[-\varphi/2,1]$ along every $d_j$. Linearity gives the same bounds throughout
$K$. The difference of any two numbers in this interval has absolute value
at most $A$, so every translated strip contains $w$.
[Pentagon supporting lines](../../TDCSG/Walls/PentagonHull.lean)

Let $P$ and $I$ be the physical and internal projections of a label. For any
internal displacement $u$, select weight-zero labels $b$ by the decagon test on
$I(b)+u$. If $z$ has all five neighbors in this pattern, lift $z-d_0$ to a
weight-zero label $b$ and put $a=b+e_0$, where $e_i$ is the $i$th unit label.
The label $a$ has weight one and $P(a)=z$. For every $i$, the lift of $z-d_i$
has weight zero and is uniquely $a-e_i$ by injectivity on that layer.
Since $I(e_i)=d_i^2$, the five decagon tests are exactly the geometric
identity above at $w=I(a)+u$. Conversely, a weight-one label passing the
pentagon test on $I(a)+u$ supplies all five neighbors via the labels $a-e_i$.

Thus the five-neighbor centers of the shifted decagonal pattern are the
physical projections of exactly the weight-one labels with $I(a)+u\in K$.
At $u=0$ the decagonal pattern is the switch limit. The inequalities are
closed throughout, including at the pentagon boundary.
[Lean extraction theorem](../../TDCSG/Walls/PentagonStar.lean)
