# The sharp contact radius for middle-level walks

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At a positive radius $r$, every simple walk in the two middle levels
of a generic Penrose shift has a point on its last circle strictly
outside all earlier closed disks if and only if $r<2(\varphi-1)$.
The disk at site $a$ is centered at $2P(a)$. The statement includes
walks of a single site. [Formal statement](../../TDCSG/Walls/DeepThreshold.lean)

## An 18-site obstruction

Set $p=(-4,-1,4,4,-1)$ and $q_i=p+e_i$. Visit the $q_i$ in
order, taking the following route for each $i=0,1,2,3$, with
$j=i+3\bmod 5$:

$$
q_i\to p+e_i-e_j\to p+e_i-e_j+e_{i+1}\to
p+e_{i+1}-e_j\to q_{i+1}.
$$

The last step is $q_4\to p$. The 17 steps change one coordinate
by one, and the weights alternate between three and two. The 18
labels are distinct. If two projections agreed, their weight
difference would be a multiple of five, by applying injectivity on
weight-zero labels to five times their difference with its constant
part removed. Since the weights are two and three, the projections
are distinct as well.

Writing $I$ for the internal projection, $I(p)=5\varphi-8$.
The offsets from $p$ have internal lengths $0$, $1$,
$\sqrt{3-\varphi}$ for the two-coordinate differences, and
$2-\varphi=(\varphi-1)^2$ for the three-coordinate offsets.
In the last case $I(e_i+e_{i+1})=(\varphi-1)I(e_{i+3})$.
Thus for $|u|\le 1/100$, all the shifted internal projections
have norm at most $1/10+59/50+1/100<\varphi^2/2$.
The disk of radius $\varphi^2/2$ lies in both middle pentagons,
since the unit-radius pentagon has inradius $\varphi/2$ and both
middle levels scale it by $\varphi$. The walk exists at the generic
shift $1/101$, and its projected sites belong to either one-sided
Penrose patch. [Walk and membership](../../TDCSG/Walls/DeepRing.lean)

For a vector $w$ of norm $r$ from the final center, choose a
direction $\zeta^i$ within $36^\circ$ of $w$. The disk at
$2P(q_i)$ covers the contact exactly when
$$
 |w-2\zeta^i|^2=r^2+4-4\operatorname{Re}(w\overline{\zeta^i})\le r^2.
$$
The real component is at least $r\varphi/2$, which is at least
one for $r\ge2(\varphi-1)$. Lean gets the same component bound
by maximizing the real linear functional over the five vertices
of the pentagon, whose inball has radius $\varphi/2$.
Equality is included because the earlier disks are closed.
[Ordered walk and contact diagrams](../figures/walls/07-deep-ring.svg)

## Clearance below the threshold

Fix the last label $a$. Use the contact $2P(a)-r$ at weight
two and $2P(a)+r$ at weight three. The clearance theorem compares
this point with every other middle-level disk at the same generic
shift. For an unscaled physical displacement of at least
$2(\varphi-1)$, the triangle inequality gives strict clearance.
The short-difference classification leaves same-level adjacent
roots and cross-level unit steps. The component bounds for these
directions give strict clearance at the same contact.
[Clearance theorem](../../TDCSG/Walls/DeepClearance.lean)

The obstruction concerns the last contact on the all-active
branch. Other histories can have different transported test centers.
